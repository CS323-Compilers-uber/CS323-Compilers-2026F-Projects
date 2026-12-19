# Project 6 优化清单与源码索引

答辩目标版本为 `submit6`（`bb08b19`）。当前检出的 `defense-core`（`fbe4757`）是精简基线。下表以目标版本为准，最后一节列出基线差异。源码链接固定到对应提交，切换分支后仍可查阅。

优化目录为 `src/main/java/impl/opt/`。其中 19 个 Java 文件包含调度、分析和多种优化。同一个文件可能实现多项优化，例如 `Unroll.java` 同时负责循环展开和部分取余优化。每项先列主要实现，再列关键协作文件。本文记录实现与触发条件，未测量加速比。

## 1. 优化从哪里开始

[IRGenerator.java][IRGenerator] 构建内存中的 IR，调用 [Optimizer.java][Optimizer] 的 `run()`，再由 [Printer.java][Printer] 输出 LLVM IR。按照实际调用顺序，可分为五步。

1. **构建 SSA**。逐函数删除不可达块，提升全局标量和局部变量，再化简表达式与控制流。
2. **处理整个模块**。先内联函数，再检查全局数组能否缩窄为字节数组。
3. **清理分支与访存**。展开小块内存操作，交替执行化简、控制流清理、全局值编号和分支转换。外层最多调用四次 `IfConvert.run()`，每次调用内部会反复转换到稳定。
4. **优化算术与循环**。先做轻量强度削减，再展开循环，最后改写剩余的常量除法和取余。推迟除法展开可以避免过早增大循环体，影响展开倍数。
5. **整理地址与 φ 节点**。先复用相邻地址，再建立指针归纳变量，最后将部分 φ 节点改写为栈槽读写。

设置 `SPL_NO_OPT=1` 可直接生成未优化 IR。[Verifier.java][Verifier] 调用 LLVM 检查 IR 格式与结构。优化抛出被捕获的异常或校验器明确拒绝 IR 时，编译器会重新生成未优化版本。通过校验仍需用测试检查程序输出。

## 2. SSA、表达式和控制流

SSA 指静态单赋值形式。控制流汇合时，φ 节点根据实际到达的前驱选择对应的值。

| 优化项 | 主要实现与协作文件 | 具体改写 |
| --- | --- | --- |
| 控制流图简化 | [Cfg.java][Cfg]、[BasicBlock.java][BasicBlock] | 折叠常量分支和两路同目标的分支，删除不可达块，合并直连块，绕过空跳转块，同时修正 φ 的前驱。 |
| 全局标量局部化 | [PromoteGlobals.java][PromoteGlobals]、[Mem2Reg.java][Mem2Reg] | 将函数内有写入、仅直接读写的全局 `i32` 缓存到局部槽。进入函数时读入，调用 SPL 函数前和返回前写回，调用后重新读入。 |
| 局部变量提升到 SSA | [Mem2Reg.java][Mem2Reg]、[DomTree.java][DomTree] | 对地址仅用于直接读写的 `i32 alloca`，在迭代支配边界插入 φ，沿支配树重命名，用 SSA 值替换栈槽读写。 |
| 常量折叠 | [Fold.java][Fold]、[Simplify.java][Simplify]、[Const.java][Const] | 编译期计算常量算术、比较、类型转换及幂运算，按目标位宽截断。二元折叠会跳过除零和越界移位等情况。 |
| 代数与布尔化简 | [Simplify.java][Simplify]、[Fold.java][Fold] | 消去 `x + 0`、`x * 1`、重复取反和多余的布尔扩展，合并常数项，消除输入相同的 φ 与 `select`。 |
| 条件计数化简 | [Simplify.java][Select]、[Unroll.java][PrivateSum] | 在使用关系满足限制时，把 `c ? n + 1 : n` 改成 `n + zext(c)`，让后续循环优化能识别累加模式。 |
| 死代码消除（DCE） | [Dce.java][Dce]、[Instruction.java][Instruction]、[Simplify.java][Simplify] | 从写内存、跳转、返回和有副作用的调用反向标记依赖，删除其余指令，包括只互相引用的无用 φ 环。 |

## 3. 函数调用、分支和内存

| 优化项 | 主要实现与协作文件 | 具体改写 |
| --- | --- | --- |
| 小函数内联 | [Inliner.java][Inliner]、[Function.java][Function]、[BasicBlock.java][BasicBlock] | 把符合限制的被调函数复制到调用处，替换实参并合并返回值。普通内联要求被调函数至多 5 个块、60 条指令且无 φ，另有调用方大小等限制。 |
| 有限递归内联 | [Inliner.java][Inliner] | 按同一份函数快照复制自递归调用点，最多展开三轮。对特定单参数分支递归，在调用前先检查能否直接返回。 |
| 短分支转条件选择 | [IfConvert.java][IfConvert]、[Gvn.java][Gvn]、[Alias.java][Alias] | 将短三角形或菱形分支中的计算移到分支前，用 `select` 选择结果或写入值。跳过调用和可能出错的除法，对提前执行的数组读取保护地址。 |
| 全局数组缩窄 | [NarrowArrays.java][NarrowArrays]、[Bounds.java][Bounds]、[StrengthReduce.java][StrengthReduce] | 对零初始化且只直接读写元素的一维全局数组，若所有写入值都能用同一种方式还原，则将 `i32` 元素改为 `i8`。写时截断，读时统一符号扩展或零扩展。 |
| 小块清零与复制展开 | [ExpandMemOps.java][ExpandMemOps]、[Gvn.java][Gvn] | 将不超过 64 字节、长度为 4 的倍数的清零或复制展开为逐字读写。复制时先读完再写，保留源和目标重叠时的语义。 |
| 全局值编号（GVN）与公共子表达式消除 | [Gvn.java][Gvn]、[DomTree.java][DomTree]、[Instruction.java][Instruction] | 在支配树上复用已有的等价纯计算，包括算术、比较、转换和地址计算。离开支配子树时撤销该范围内的记录。 |
| 冗余读取消除与存储转发 | [Gvn.java][Memory]、[Alias.java][Alias]、[OffsetGeps.java][OffsetGeps] | 复用同地址已读或刚写入的值，可能重叠的写入会使记录失效。跨块传递要求子块只有当前块这一个前驱。 |
| 冗余写入消除 | [Gvn.java][Memory]、[Alias.java][Alias] | 同一基本块内，若后一次写入完全覆盖上一次同地址同类型的写入，且中间没有可能观察到旧值的读取或调用，则删除前一次写入。 |

## 4. 整数运算与强度削减

| 优化项 | 主要实现与协作文件 | 具体改写 |
| --- | --- | --- |
| 乘法与幂运算 | [StrengthReduce.java][StrengthReduce]、[Fold.java][Fold] | 乘以 2 的幂改用左移。适用的常量指数用平方求幂，底数为 2 的动态指数用范围判断和移位。 |
| 2 的幂除法与取余 | [StrengthReduce.java][Divide]、[Bounds.java][Bounds]、[Simplify.java][Simplify] | 非负数除以 8 可右移 3 位，模 8 可取低 3 位。一般有符号除法需要处理负数向零截断。仅判断余数是否为零时可直接检查低位。 |
| 常量除法与取余 | [StrengthReduce.java][Divide] | 对适用的常量除数（绝对值不是 2 的幂），用 64 位乘法、移位和符号修正求商，再从商恢复余数。范围允许时，将乘加式中的常系数并入乘数。 |
| 商与余数共享 | [StrengthReduce.java][Rewrite]、[Gvn.java][Gvn] | 同块同时求 `x / d` 和 `x % d` 时，将取余写为 `x - (x / d) * d`，由 GVN 合并重复的除法。 |
| 有界余数修正 | [StrengthReduce.java][Divide] | 对绝对值小于两倍模数的特定加减式，用比较和条件加减模数代替取余。 |
| 消除循环条件中的除法 | [StrengthReduce.java][Rewrite]、[Bounds.java][Counter] | 确认 `i` 是正计数器且商只有一个使用者时，将 `i <= x / i` 改成 64 位的 `i * i <= x`。 |

## 5. 循环、地址计算与最终输出

GEP 是 LLVM 的 `getelementptr` 指令，用于根据基址与下标计算地址。下面把 `Unroll.java` 中的几类改写分开列出，便于按方法查找。

| 优化项 | 主要实现与协作文件 | 具体改写 |
| --- | --- | --- |
| 单基本块计数循环展开 | [Unroll.java][Unroll]、[Fold.java][Fold] | 按循环体大小初选 16、8、4 或 2 倍展开，再按除法开销和递推周期调整。用 64 位条件判断能否执行整组，剩余迭代走原循环。 |
| 连续下标取余复用 | [Unroll.java][Unroll]、[Bounds.java][Bounds] | 对从非负值开始、步长为 1 的计数器，在模数满足限制时只计算一次 `i % d`。后续副本加上偏移，必要时减一次 `d`。 |
| 累加和延迟取余 | [Unroll.java][PrivateSum] 的 `privateSum()`、[Bounds.java][Bounds] | 当组内中间余数不会被其他计算使用且范围允许时，按奇偶两路累加，组末合并取余。必要时扩展到 64 位。 |
| 跳过无效取余 | [Unroll.java][Within] 的 `within()`、[StrengthReduce.java][StrengthReduce] | 根据每步增量的绝对值上界检查整组累加和能否保持在 `(-d, d)`。满足时省略该组取余，否则走原循环。 |
| 乘加取余递推 | [Unroll.java][Chain] 的 `chain()`、[Bounds.java][Bounds] | 对 `x = (a*x + t) % d` 估计可连续计算的步数，将递推拆成初值乘幂和增量两部分，按周期取余，缩短前后迭代的依赖。 |
| 跳过冗余偶数候选 | [Unroll.java][SkipEven] 的 `skipEven()` | 对从 2 开始、搜索 `x % d == r` 且 `r` 为 −1、0 或 1 的特定双块循环，若 2 未命中，跳过后续正偶数，同时保留跳步前后的继续条件。 |
| 相邻地址复用 | [OffsetGeps.java][OffsetGeps]、[Dce.java][Dce] | 同块内两个数组地址只有一维相差常量时，从已有地址按元素偏移。例如从 `&a[i]` 得到 `&a[i+1]`，随后清理无用计算。 |
| 行地址外提与指针归纳变量 | [PointerIv.java][PointerIv]、[OffsetGeps.java][OffsetGeps] | 把循环不变的行地址移到循环前。对反复使用的固定步长地址，先计算起始指针，再逐轮递增。固定列访问可以按整行跨度前进。 |
| 选择性降低 φ 节点 | [Mem2Reg.java][LowerPhis] 的 `lowerPhis()` | 对满足条件且只有一个 φ 的块，将整数或指针 φ 改为前驱写入私有栈槽、使用方读取，减少 clang `-O0` 生成的边上复制。 |

## 6. 三个共享分析文件

| 分析 | 提供的信息 | 谁使用它 |
| --- | --- | --- |
| [DomTree.java][DomTree] | 计算直接支配者、支配树和支配边界，判断哪些定义在所有到达路径上都有效。 | `Mem2Reg` 放置 φ 并重命名，`Gvn` 控制值的复用范围。 |
| [Alias.java][Alias] | 根据根对象、字段、常量下标和相对偏移判断地址是否可能重叠。无法排除重叠时保守处理。 | `Gvn` 判断哪些内存记录失效，`IfConvert` 识别可直接访问的对象。 |
| [Bounds.java][Bounds] | `counter()` 识别受限的递增计数器，`upper()` 推导非负上界。负返回值表示未取得可用的非负上界。 | `NarrowArrays` 判断能否缩窄，`StrengthReduce` 和 `Unroll` 判断算术改写条件。 |

## 7. 当前基线与答辩版本的区别

两个版本共用 13 个优化目录文件名。基线另有 `DemotePhis.java`，目标版本另有 6 个文件，因此分别为 14 和 19 个文件。

| 对照项 | [defense-core · fbe4757][CoreOptimizer] | [submit6 · bb08b19][Optimizer] |
| --- | --- | --- |
| 新增文件 | 无右列六个文件 | `Inliner.java`、`IfConvert.java`、`NarrowArrays.java`、`ExpandMemOps.java`、`PointerIv.java`、`Bounds.java` |
| 全局变量 | [PromoteGlobals.java][CoreGlobals] 按循环提升，在循环出口写回 | 按函数提升，在调用与返回处同步 |
| 分支处理 | [Cfg.java][CoreCfg] 还包含短路条件的跳转穿线 `threadBranches()` | 移除该方法，加入短分支转 `select` |
| 循环处理 | [Unroll.java][CoreUnroll] 支持计数循环展开，部分取余循环单独执行首轮 | 调整展开阈值，加入连续下标、累加和、乘加递推与偶数候选的取余优化 |
| 强度削减 | [StrengthReduce.java][CoreStrength] 额外将乘以 `2^k ± 1` 改写为移位加减 | 移除独立的 `multiplies()`，增加范围判断、商共享和有界余数修正 |
| φ 节点处理 | [DemotePhis.java][CoreDemote] 根据活跃性让相关 φ 共享栈槽 | 删除独立文件，改由 `Mem2Reg.lowerPhis()` 处理符合条件的单 φ 块 |

[Alias]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Alias.java#L56
[BasicBlock]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/ir/BasicBlock.java#L7
[Bounds]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Bounds.java#L33
[Cfg]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Cfg.java#L29
[Chain]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Unroll.java#L375
[Const]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/ir/Const.java#L4
[CoreCfg]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/fbe4757cea91b2dcba6f49933837b5d7c552b7ca/src/main/java/impl/opt/Cfg.java#L119
[CoreDemote]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/fbe4757cea91b2dcba6f49933837b5d7c552b7ca/src/main/java/impl/opt/DemotePhis.java#L46
[CoreGlobals]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/fbe4757cea91b2dcba6f49933837b5d7c552b7ca/src/main/java/impl/opt/PromoteGlobals.java#L36
[CoreOptimizer]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/fbe4757cea91b2dcba6f49933837b5d7c552b7ca/src/main/java/impl/opt/Optimizer.java#L26
[CoreStrength]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/fbe4757cea91b2dcba6f49933837b5d7c552b7ca/src/main/java/impl/opt/StrengthReduce.java#L61
[CoreUnroll]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/fbe4757cea91b2dcba6f49933837b5d7c552b7ca/src/main/java/impl/opt/Unroll.java#L108
[Counter]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Bounds.java#L17
[Dce]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Dce.java#L22
[Divide]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/StrengthReduce.java#L110
[DomTree]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/DomTree.java#L27
[ExpandMemOps]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/ExpandMemOps.java#L28
[Fold]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Fold.java#L15
[Function]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/ir/Function.java#L12
[Gvn]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Gvn.java#L39
[IRGenerator]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/IRGenerator.java#L46
[IfConvert]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/IfConvert.java#L33
[Inliner]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Inliner.java#L20
[Instruction]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/ir/Instruction.java#L141
[LowerPhis]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Mem2Reg.java#L124
[Mem2Reg]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Mem2Reg.java#L44
[Memory]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Gvn.java#L78
[NarrowArrays]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/NarrowArrays.java#L19
[OffsetGeps]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/OffsetGeps.java#L41
[Optimizer]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Optimizer.java#L15
[PointerIv]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/PointerIv.java#L41
[Printer]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/ir/Printer.java#L15
[PrivateSum]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Unroll.java#L337
[PromoteGlobals]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/PromoteGlobals.java#L19
[Rewrite]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/StrengthReduce.java#L54
[Select]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Simplify.java#L187
[Simplify]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Simplify.java#L25
[SkipEven]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Unroll.java#L33
[StrengthReduce]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/StrengthReduce.java#L35
[Unroll]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Unroll.java#L25
[Verifier]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/Verifier.java#L18
[Within]: https://github.com/CS323-Compilers-uber/CS323-Compilers-2026F-Projects/blob/bb08b199ed908ea20aca7ffa2e2d524782161383/src/main/java/impl/opt/Unroll.java#L410
