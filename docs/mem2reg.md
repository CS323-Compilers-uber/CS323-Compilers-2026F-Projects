你负责的这部分是 **SSA 与内存寻址优化**，第一个文件 [`Mem2Reg.java`](src/main/java/impl/opt/Mem2Reg.java) 是其中非常核心的一个优化 Pass，也是理解后续支配树、别名分析和循环优化的基础。

Mem2Reg 的全称是 **Memory to Register Promotion（内存到寄存器的提升）**。

它主要解决一个问题：

> 如何将通过 `alloca`、`load`、`store` 访问的局部变量转换成直接使用 SSA 值的形式，从而消除不必要的内存访问？

你们项目采用的是经典的 **基于支配边界（Dominance Frontier）的 SSA 构造算法，也就是 Cytron 等人提出的算法**。

当前工作区中的文件有 174 行，截图中的 151 行可能对应之前的版本或格式。

---

# 1. 为什么需要 Mem2Reg？

## 1.1 优化前

考虑下面一段 C 代码：

```c
int foo(int a) {
    int x = 10;
    x = x + a;
    x = x * 2;
    return x;
}
```

在编译器前端生成 IR 时，最简单的方法是给每一个局部变量分配一块栈空间。

对应的 LLVM IR：

```llvm
define i32 @foo(i32 %a) {
entry:
    %x = alloca i32

    store i32 10, ptr %x

    %v1 = load i32, ptr %x
    %v2 = add i32 %v1, %a
    store i32 %v2, ptr %x

    %v3 = load i32, ptr %x
    %v4 = mul i32 %v3, 2
    store i32 %v4, ptr %x

    %v5 = load i32, ptr %x
    ret i32 %v5
}
```

回顾一下三种指令：

| 指令 | 作用 |
|---|---|
| `alloca` | 分配栈空间，返回地址 |
| `store` | 将一个值写入指定地址 |
| `load` | 从指定地址读取一个值 |

这里所有针对 `x` 的操作都需要经过内存。

```text
          10
           │
         STORE
           ▼
      ┌─────────┐
      │ 内存 x   │
      └─────────┘
           │
          LOAD
           ▼
         ADD a
           │
         STORE
           ▼
      ┌─────────┐
      │ 内存 x   │
      └─────────┘
           │
          LOAD
           ▼
         MUL 2
           │
         STORE
           ▼
      ┌─────────┐
      │ 内存 x   │
      └─────────┘
           │
          LOAD
           ▼
          RET
```

但实际上，编译器完全可以知道每一次 `load` 读取的值来自哪一次 `store`。

---

## 1.2 Mem2Reg 优化后

直接将每次读取替换成对应的计算结果：

```llvm
define i32 @foo(i32 %a) {
entry:
    %v2 = add i32 10, %a
    %v4 = mul i32 %v2, 2
    ret i32 %v4
}
```

数据流变成：

```text
      10       %a
        \     /
         ▼   ▼
          ADD
           │
           ▼
          MUL ◄── 2
           │
           ▼
          RET
```

优化效果：

| 指令 | 优化前 | 优化后 |
|---|---:|---:|
| ALLOCA | 1 | 0 |
| LOAD | 3 | 0 |
| STORE | 3 | 0 |
| ADD | 1 | 1 |
| MUL | 1 | 1 |
| RET | 1 | 1 |
| **总计** | **10** | **3** |

这就是 Mem2Reg 的基本思想。

需要注意，这里的 Register 指的是 LLVM IR 中的虚拟寄存器（SSA Value），最终是否放入物理寄存器，由后端的寄存器分配算法决定。

---

# 2. 什么是 SSA？

SSA 全称为 **Static Single Assignment（静态单赋值形式）**。

核心要求：

**每个 SSA 名字在程序文本中只能被定义一次。**

例如普通程序：

```c
int x = 10;
x = x + 1;
x = x * 2;
return x;
```

同一个变量 `x` 被赋值了三次。

转换成 SSA 形式：

```c
x1 = 10;
x2 = x1 + 1;
x3 = x2 * 2;
return x3;
```

每一次赋值都会产生一个新的版本。

```text
普通变量                SSA 变量

x = 10                 x1 = 10
   │                       │
   ▼                       ▼
x = x + 1              x2 = x1 + 1
   │                       │
   ▼                       ▼
x = x * 2              x3 = x2 * 2
```

这样，每一个值都有唯一的定义位置，编译器可以直接建立 Def-Use 关系。

严格来说，Mem2Reg 前的 LLVM IR 已经满足 SSA 对虚拟寄存器的要求，`%x` 这个地址也只被定义了一次。真正反复变化的是 `%x` 指向的内存内容。Mem2Reg 将这部分可变的内存状态也转换成显式的 SSA 值。

---

# 3. Mem2Reg 最大的困难：控制流分支

如果整个函数只有一个基本块，那么 Mem2Reg 很简单。

只需要维护一个映射：

```java
Map<Instruction, Value> current;
```

记录每个变量当前对应的值：

```text
遇到 store → 更新 current
遇到 load  → 查询 current
```

但是遇到分支时，问题就复杂了。

## 3.1 一个 if-else 的例子

```c
int foo(int cond) {
    int x;

    if (cond) {
        x = 10;
    } else {
        x = 20;
    }

    return x;
}
```

优化前的 IR：

```llvm
entry:
    %x = alloca i32
    %c = icmp ne i32 %cond, 0
    br i1 %c, label %then, label %else

then:
    store i32 10, ptr %x
    br label %merge

else:
    store i32 20, ptr %x
    br label %merge

merge:
    %v = load i32, ptr %x
    ret i32 %v
```

对应的控制流图：

```text
                entry
             %x = alloca
                  │
             判断 cond
              /      \
          true        false
            /          \
           ▼            ▼
        then           else
      store 10       store 20
           \            /
            \          /
             ▼        ▼
                merge
              load %x
                 │
                RET
```

问题来了：

```llvm
%v = load i32, ptr %x
```

这个 `load` 应该替换为 `10` 还是 `20`？

编译期间无法直接确定，因为取决于运行时经过哪条控制流路径。

因此需要引入 **φ 指令（Phi Node）**。

## 3.2 引入 PHI

优化后：

```llvm
entry:
    %c = icmp ne i32 %cond, 0
    br i1 %c, label %then, label %else

then:
    br label %merge

else:
    br label %merge

merge:
    %x = phi i32 [10, %then], [20, %else]
    ret i32 %x
```

```text
                 entry
                /     \
               ▼       ▼
            then       else
            x₁=10      x₂=20
               \       /
                ▼     ▼
                 merge
           x₃ = φ(x₁, x₂)
                   │
                  RET
```

PHI 根据控制流进入当前基本块时所经过的前驱边选择对应的值。

因此：

```llvm
%x = phi i32 [10, %then], [20, %else]
```

表示：

- 从 `then` 进入，`%x = 10`。
- 从 `else` 进入，`%x = 20`。

现在 `alloca`、`store`、`load` 就可以全部删除。

---

# 4. Mem2Reg 的整体算法

现在可以理解为什么实现 Mem2Reg 需要解决两个核心问题：

1. **在哪里插入 PHI？**
2. **每个 LOAD 应该使用哪个 SSA 值？**

你们项目使用的解决方案分别是：

- Iterated Dominance Frontier，迭代支配边界。
- SSA Renaming，SSA 重命名。

整个文件的结构如下：

| 方法 | 行号 | 作用 |
|---|---|---|
| 构造函数 | 39–43 | 建立支配树和待提升变量集合 |
| `run()` | 45–54 | 收集可以提升的 alloca |
| `isPromotable()` | 56–68 | 判断局部变量是否允许提升 |
| `promote()` | 70–94 | 计算 PHI 插入位置 |
| `rename()` | 100–130 | SSA 重命名，消除 load/store |
| `lowerPhis()` | 137–173 | 后期选择性地将 PHI 降低为内存操作 |

主算法流程：

```text
               原始 LLVM IR
                     │
                     ▼
             removeUnreachable()
               删除不可达块
                     │
                     ▼
                Mem2Reg.run()
                     │
                     ▼
              isPromotable()
             筛选能够提升的变量
                     │
                     ▼
                 DomTree
                构建支配树
                     │
                     ▼
              dom.frontiers()
                计算支配边界
                     │
                     ▼
                 promote()
                 插入 PHI
                     │
                     ▼
                  rename()
              替换 LOAD
              删除 STORE
              填充 PHI
                     │
                     ▼
                删除 ALLOCA
                     │
                     ▼
                 SSA 形式
```

---

# 5. 成员变量与构造函数

[第 34–43 行](src/main/java/impl/opt/Mem2Reg.java#L34)

```java
private final Function function;
private final DomTree dom;

private final Map<Instruction, Instruction> phiAlloca =
    new HashMap<>();

private final Set<Instruction> promoted;
```

这四个字段非常重要。

| 字段 | 含义 |
|---|---|
| `function` | 当前正在优化的函数 |
| `dom` | 当前函数的支配树 |
| `phiAlloca` | 每条新插入的 PHI 对应哪个原始变量 |
| `promoted` | 所有确定能够提升的 alloca |

构造函数：

```java
private Mem2Reg(
    Function function,
    List<Instruction> allocas
) {
    this.function = function;
    this.dom = new DomTree(function);
    this.promoted = new HashSet<>(allocas);
}
```

## 5.1 为什么需要 phiAlloca？

考虑以下代码：

```c
int x, y;

if (cond) {
    x = 10;
    y = 100;
} else {
    x = 20;
    y = 200;
}

return x + y;
```

在 `merge` 基本块中，需要插入两条 PHI：

```llvm
%x3 = phi i32 [10, %then], [20, %else]
%y3 = phi i32 [100, %then], [200, %else]
```

但在刚插入 PHI 时，操作数还没有填充。

```llvm
%x3 = phi i32 ...
%y3 = phi i32 ...
```

如何知道第一条 PHI 对应原始变量 `x`，第二条 PHI 对应原始变量 `y`？

通过：

```java
phiAlloca.put(phiX, allocaX);
phiAlloca.put(phiY, allocaY);
```

建立映射：

```text
phiAlloca

    PHI X ─────────► ALLOCA X
    PHI Y ─────────► ALLOCA Y
```

注意，这里没有使用变量名字符串，而是直接使用 IR 的 `Instruction` 对象作为变量身份。

不同作用域中即使存在同名局部变量，只要对应不同的 `alloca` 对象，就可以正确区分。

---

# 6. run() —— 收集可以提升的局部变量

[第 45–54 行](src/main/java/impl/opt/Mem2Reg.java#L45)

```java
public static boolean run(Function f) {
    List<Instruction> allocas = f
        .entry()
        .insts.stream()
        .filter(i -> i.op == Op.ALLOCA && isPromotable(i))
        .toList();

    if (allocas.isEmpty()) return false;

    new Mem2Reg(f, allocas).promote(allocas);
    return true;
}
```

等价于：

```java
List<Instruction> allocas = new ArrayList<>();

for (Instruction i : f.entry().insts) {
    if (i.op == Op.ALLOCA && isPromotable(i)) {
        allocas.add(i);
    }
}
```

## 6.1 为什么只遍历 entry 基本块？

因为之前的 [`IRBuilder.java`](src/main/java/impl/ir/IRBuilder.java#L42) 中：

```java
public Instruction alloca(String typeText) {
    Instruction a = Instruction.alloca(typeText);
    entry.insert(allocaCount++, a);
    return a;
}
```

你们的 IRBuilder 已经将局部变量的栈空间分配集中放到了入口基本块。

例如：

```c
int foo() {
    int a;

    if (...) {
        int b;
    }

    while (...) {
        int c;
    }
}
```

虽然变量声明位置不同，但生成的 IR 可以是：

```llvm
entry:
    %a = alloca i32
    %b = alloca i32
    %c = alloca i32
    ...
```

因此只需要扫描 `entry` 就能找到这些候选变量。

---

# 7. isPromotable() —— 哪些变量可以提升？

[第 56–68 行](src/main/java/impl/opt/Mem2Reg.java#L56)

```java
static boolean isPromotable(Instruction alloca) {
    if (!alloca.typeText.equals("i32")) return false;

    for (Instruction user : alloca.users) {
        if (user.op == Op.LOAD) continue;

        if (
            user.op == Op.STORE &&
            user.op(1) == alloca &&
            user.op(0) != alloca
        ) continue;

        return false;
    }

    return true;
}
```

**这个方法判断能否安全消除一个变量的内存地址。**

需要满足两个核心条件：

1. 分配的是 `i32` 类型。
2. 地址只被直接用于 `load` 和 `store`，没有发生地址逃逸。

## 7.1 条件一：只支持 i32

```java
if (!alloca.typeText.equals("i32")) return false;
```

可以提升：

```llvm
%x = alloca i32
```

当前实现不提升：

```llvm
%a = alloca [100 x i32]
%p = alloca ptr
%c = alloca i8
```

这是你们项目的实现范围。

一般的 Mem2Reg 算法也可以支持其他标量类型。

数组则涉及不同元素、动态索引和地址运算，需要额外分析。

---

## 7.2 条件二：允许直接 LOAD

```java
if (user.op == Op.LOAD) continue;
```

例如：

```llvm
%x = alloca i32
%a = load i32, ptr %x
```

可以安全提升，因为编译器可以直接找到读取 `%x` 的地方。

---

## 7.3 条件三：允许直接 STORE

```java
if (
    user.op == Op.STORE &&
    user.op(1) == alloca &&
    user.op(0) != alloca
) continue;
```

回顾 `Instruction.store()`：

```java
public static Instruction store(Value v, Value ptr) {
    Instruction i = new Instruction(Op.STORE, Ty.VOID);

    i.addOperand(v);
    i.addOperand(ptr);

    return i;
}
```

因此：

```llvm
store i32 10, ptr %x
```

对应：

```java
user.op(0) = 10
user.op(1) = x
```

判断条件：

```java
user.op(1) == alloca
```

说明 `%x` 是被写入的目标地址。

而：

```java
user.op(0) != alloca
```

要求 `%x` 的地址本身没有作为数据被存储。

例如下面这种情况：

```llvm
store ptr %x, ptr %p
```

表示：

```c
p = &x;
```

地址已经被保存到其他地方，后续可以通过 `%p` 间接访问 `%x`。

编译器就无法只通过 `%x` 的直接 load/store 判断变量的全部取值。

---

## 7.4 什么是地址逃逸？

例如：

```c
int foo() {
    int x = 10;

    modify(&x);

    return x;
}
```

对应：

```llvm
%x = alloca i32
store i32 10, ptr %x
call void @modify(ptr %x)
%v = load i32, ptr %x
ret i32 %v
```

如果编译器错误地将它优化为：

```llvm
ret i32 10
```

就可能产生错误结果。

因为：

```c
void modify(int *p) {
    *p = 100;
}
```

可能修改了 `x`。

因此当发现：

```java
user.op == Op.CALL
```

就会执行：

```java
return false;
```

这里采取的是保守策略，遇到无法直接分析的地址使用就不提升。

### 总结

| alloca 的使用方式 | 是否允许提升 |
|---|---|
| `load i32, ptr %x` | ✓ |
| `store i32 10, ptr %x` | ✓ |
| `store ptr %x, ptr %p` | ✗ |
| `call void @foo(ptr %x)` | ✗ |
| `getelementptr i32, ptr %x, ...` | ✗ |
| 分配数组 | ✗ |

---

# 8. 理解 promote() 之前：什么是支配关系？

接下来是整个 Mem2Reg 最重要的理论部分。

虽然 `DomTree.java` 是你负责的第二个文件，但现在需要先理解三个概念，否则后面的 PHI 插入算法很难看懂。

## 8.1 Dominator（支配者）

如果从函数入口到基本块 B 的**所有路径**都必须经过 A，那么称 A 支配 B。

记作：

$$A\ dom\ B$$

例如：

```text
              A
             / \
            ▼   ▼
            B   C
             \ /
              ▼
              D
              │
              ▼
              E
```

支配集合：

| 基本块 | 支配它的基本块 |
|---|---|
| A | A |
| B | A、B |
| C | A、C |
| D | A、D |
| E | A、D、E |

为什么 B 不支配 D？

因为存在另一条路径：

```text
A → C → D
```

不经过 B。

为什么 D 支配 E？

因为任何到达 E 的路径都必须经过 D。

---

## 8.2 Immediate Dominator（直接支配者）

一个基本块可能有多个支配者，其中离它最近的严格支配者称为直接支配者，简称 `idom`。

以上面的例子：

```text
idom(B) = A
idom(C) = A
idom(D) = A
idom(E) = D
```

根据 `idom` 可以构造支配树：

```text
       CFG                       Dominator Tree

        A                              A
       / \                          /  |  \
      B   C                        B   C   D
       \ /                                 │
        D                                  E
        │
        E
```

**CFG 和支配树是两种不同的图。**

- CFG 表示程序运行时可能经过哪些路径。
- 支配树表示执行一个基本块之前，必然已经执行过哪些支配块。

Mem2Reg 的 `rename()` 正是按照支配树进行遍历。

---

## 8.3 Dominance Frontier（支配边界）

支配边界是理解 PHI 插入位置的核心。

考虑：

```text
             A
            / \
           B   C
            \ /
             D
```

B 支配自己，但不能严格支配 D，因为还有另一条通过 C 到达 D 的路径。

D 就位于 B 的支配边界上。

同理，D 也位于 C 的支配边界上。

```text
DF(B) = {D}
DF(C) = {D}
```

正式定义：

$$
DF(X)=\{Y\mid
\exists P\in Pred(Y),\
X\ dom\ P
\land
X\text{ 不严格支配 }Y
\}
$$

直观理解：

**支配边界是一个定义沿控制流传播时，可能开始与其他定义汇合的位置。**

例如：

```text
              A
             / \
            ▼   ▼
            B   C
          x=1   x=2
             \ /
              ▼
              D
           x=φ(1,2)
```

B 和 C 都对 `x` 进行了赋值，它们的支配边界包含 D，因此 D 是插入 PHI 的位置。

---

# 9. promote() —— 在正确的位置插入 PHI

[第 70–94 行](src/main/java/impl/opt/Mem2Reg.java#L70)

```java
private void promote(List<Instruction> allocas) {
    Map<BasicBlock, Set<BasicBlock>> df =
        dom.frontiers();

    for (Instruction alloca : allocas) {
        Set<BasicBlock> defs = new HashSet<>();

        for (Instruction user : alloca.users) {
            if (user.op == Op.STORE)
                defs.add(user.block);
        }

        Set<BasicBlock> hasPhi = new HashSet<>();
        Deque<BasicBlock> work = new ArrayDeque<>(defs);

        while (!work.isEmpty()) {
            BasicBlock b = work.pop();

            for (BasicBlock d : df.get(b)) {
                if (!hasPhi.add(d)) continue;

                Instruction phi = Instruction.phi(Ty.I32);
                d.insert(0, phi);
                phiAlloca.put(phi, alloca);

                if (!defs.contains(d))
                    work.push(d);
            }
        }
    }

    ...
}
```

这个方法实现的是 **Iterated Dominance Frontier（IDF，迭代支配边界）算法**。

---

## 9.1 第一步：计算支配边界

```java
Map<BasicBlock, Set<BasicBlock>> df = dom.frontiers();
```

对于下面的 CFG：

```text
             entry
              / \
             B   C
              \ /
               D
```

可能得到：

```java
df.get(entry) = {}
df.get(B)     = {D}
df.get(C)     = {D}
df.get(D)     = {}
```

这个映射由 `DomTree.java` 负责计算。

---

## 9.2 第二步：寻找变量的定义块

```java
Set<BasicBlock> defs = new HashSet<>();

for (Instruction user : alloca.users) {
    if (user.op == Op.STORE)
        defs.add(user.block);
}
```

这里的 `defs` 表示哪些基本块对当前变量进行了赋值。

例如：

```llvm
entry:
    %x = alloca i32
    br i1 %cond, label %B, label %C

B:
    store i32 10, ptr %x
    br label %D

C:
    store i32 20, ptr %x
    br label %D

D:
    %v = load i32, ptr %x
    ret i32 %v
```

`alloca.users` 包含：

```java
[
    store_10,
    store_20,
    load_x
]
```

筛选所有 `STORE`：

```java
defs = {B, C}
```

为什么用 `Set`？

因为同一个基本块可能多次对变量赋值，但是计算 PHI 插入位置时只需要知道该块包含定义。

---

## 9.3 第三步：初始化工作列表

```java
Set<BasicBlock> hasPhi = new HashSet<>();

Deque<BasicBlock> work = new ArrayDeque<>(defs);
```

这三个集合要区分清楚：

| 变量 | 含义 |
|---|---|
| `defs` | 原本就包含当前变量 STORE 的基本块 |
| `hasPhi` | 已经为当前变量插入 PHI 的基本块 |
| `work` | 还需要检查其支配边界的基本块 |

初始状态：

```java
defs   = {B, C}
hasPhi = {}
work   = [B, C]
```

注意 `hasPhi` 是为每一个 `alloca` 单独创建的。

同一个基本块可以为不同变量分别插入 PHI。

---

## 9.4 第四步：遍历支配边界并插入 PHI

```java
while (!work.isEmpty()) {
    BasicBlock b = work.pop();

    for (BasicBlock d : df.get(b)) {
        if (!hasPhi.add(d)) continue;

        Instruction phi = Instruction.phi(Ty.I32);
        d.insert(0, phi);

        phiAlloca.put(phi, alloca);

        if (!defs.contains(d))
            work.push(d);
    }
}
```

还是刚才的例子：

```text
              entry
              /   \
             B     C
           x=10   x=20
              \   /
                D
```

### 第一次处理 B

```java
df.get(B) = {D}
```

D 还没有 PHI：

```java
hasPhi.add(D) // true
```

因此创建：

```java
Instruction phi = Instruction.phi(Ty.I32);
```

插入 D 的开头：

```java
D.insert(0, phi);
```

记录：

```java
phiAlloca.put(phi, allocaX);
```

此时：

```java
hasPhi = {D}
```

生成的 IR 暂时类似：

```llvm
D:
    %phi = phi i32 ...
    %v = load i32, ptr %x
    ret i32 %v
```

注意这里 PHI 还没有实际的 incoming 值。

这些值会在 `rename()` 中填充。

### 处理 C

```java
df.get(C) = {D}
```

但是：

```java
hasPhi.add(D) // false
```

说明已经为变量 `x` 在 D 插入了 PHI。

因此：

```java
if (!hasPhi.add(d)) continue;
```

避免重复插入。

---

## 9.5 最关键的问题：为什么插入 PHI 后还需要 work.push(d)？

```java
if (!defs.contains(d))
    work.push(d);
```

因为：

**新插入的 PHI 本身也是变量的一个新定义。**

这个新定义也可能和其他定义进一步汇合。

考虑嵌套分支：

```text
                  entry
                  /   \
                 A     E
                / \    │
               B   C   │
             x=1  x=2  x=3
               \ /     │
                D      │
                 \    /
                  ▼  ▼
                    F
                 return x
```

初始定义块：

```java
defs = {B, C, E}
```

支配边界：

```text
DF(B) = {D}
DF(C) = {D}
DF(D) = {F}
DF(E) = {F}
```

首先在 D 插入：

```llvm
%x1 = phi i32 [1, %B], [2, %C]
```

此时 D 对变量 `x` 产生了一个新定义。

这个定义和 E 中的 `x = 3` 又会在 F 汇合：

```llvm
%x2 = phi i32 [%x1, %D], [3, %E]
```

最终：

```text
                  entry
                  /   \
                 A     E
                / \    │
               B   C   │
             x=1  x=2  x=3
               \ /     │
                D      │
          x₁=φ(1,2)    │
                 \    /
                  ▼  ▼
                    F
              x₂=φ(x₁,3)
```

因此，需要不断计算新定义位置的支配边界，直到不再产生新的 PHI。

这就是 **Iterated Dominance Frontier** 中 Iterated 的含义。

如果 `d` 已经在 `defs` 中，它原本就被加入了工作列表，因此无须因为插入 PHI 再额外加入。

---

# 10. rename() —— SSA 重命名

[第 100–130 行](src/main/java/impl/opt/Mem2Reg.java#L100)

这是整个文件的第二个核心算法。

前面的 `promote()` 已经确定了 PHI 应该放在哪里。

接下来需要：

1. 确定变量当前对应的值。
2. 将 LOAD 替换为当前值。
3. 将 STORE 转换为当前值更新。
4. 为 PHI 填充 incoming。
5. 最终删除 ALLOCA。

先看初始化：

```java
Map<Instruction, Value> initial = new HashMap<>();

for (Instruction alloca : allocas)
    initial.put(alloca, Const.i32(0));

rename(initial);

for (Instruction alloca : allocas)
    alloca.erase();
```

这里建立的是：

```text
原始变量地址 → 当前 SSA 值
```

例如：

```java
initial = {
    allocaX : 0,
    allocaY : 0,
    allocaZ : 0
}
```

初始值使用 `0`，是由项目中 SPL 的零初始化语义决定的。一般 LLVM Mem2Reg 实现不能直接假设所有语言中的未初始化变量都是零。

---

## 10.1 rename() 的完整代码

```java
private void rename(Map<Instruction, Value> initial) {
    Deque<BasicBlock> blocks = new ArrayDeque<>();

    Deque<Map<Instruction, Value>> states =
        new ArrayDeque<>();

    blocks.push(function.entry());
    states.push(initial);

    while (!blocks.isEmpty()) {
        BasicBlock b = blocks.pop();

        Map<Instruction, Value> current =
            new HashMap<>(states.pop());

        for (Instruction i : new ArrayList<>(b.insts)) {
            if (i.op == Op.PHI && phiAlloca.containsKey(i)) {
                current.put(phiAlloca.get(i), i);

            } else if (
                i.op == Op.LOAD &&
                promoted.contains(i.op(0))
            ) {
                i.replaceAllUsesWith(
                    current.get((Instruction) i.op(0))
                );
                i.erase();

            } else if (
                i.op == Op.STORE &&
                promoted.contains(i.op(1))
            ) {
                current.put(
                    (Instruction) i.op(1),
                    i.op(0)
                );
                i.erase();
            }
        }

        for (BasicBlock s : b.successors()) {
            for (Instruction phi : s.phis()) {
                Instruction alloca = phiAlloca.get(phi);

                if (alloca != null)
                    phi.addIncoming(current.get(alloca), b);
            }
        }

        for (BasicBlock c : dom.children(b)) {
            blocks.push(c);
            states.push(current);
        }
    }
}
```

分几个部分理解。

---

## 10.2 使用两个栈遍历支配树

```java
Deque<BasicBlock> blocks = new ArrayDeque<>();

Deque<Map<Instruction, Value>> states =
    new ArrayDeque<>();
```

这里使用两个同步的栈。

| 栈 | 保存内容 |
|---|---|
| `blocks` | 等待处理的基本块 |
| `states` | 对应基本块从直接支配者继承的变量状态 |

可以理解成：

```text
blocks          states

┌─────┐        ┌────────────────┐
│  B  │  ←──→  │ x=10, y=20     │
├─────┤        ├────────────────┤
│  C  │  ←──→  │ x=10, y=20     │
├─────┤        ├────────────────┤
│  D  │  ←──→  │ x=10, y=20     │
└─────┘        └────────────────┘
```

传统 SSA 重命名算法通常采用递归遍历支配树，并为每个变量维护版本栈。

你们项目通过显式栈和状态映射副本实现相同的作用，避免了 Java 的递归调用。

---

## 10.3 为什么需要复制 current？

```java
Map<Instruction, Value> current =
    new HashMap<>(states.pop());
```

这个 `new HashMap<>()` 非常重要。

考虑：

```c
int x = 10;

if (cond) {
    x = 20;
} else {
    return x;
}
```

控制流：

```text
            entry
             x=10
             /  \
            ▼    ▼
          then   else
          x=20   return x
```

支配树：

```text
            entry
            /   \
          then  else
```

进入 `then` 时：

```java
current = {x: 10}
```

执行赋值后：

```java
current = {x: 20}
```

但进入 `else` 时，应该继承 `entry` 的状态：

```java
current = {x: 10}
```

如果两个分支共用同一个可变 `HashMap`，那么处理 `then` 时对 `x` 的修改会污染 `else`。

因此每次处理基本块时，都复制一份继承的状态。

```text
             entry
            {x:10}
             /   \
          copy   copy
           /       \
          ▼         ▼
       {x:10}     {x:10}
          │
       store 20
          ▼
       {x:20}     {x:10}
```

这保证了不同分支之间的变量状态相互独立。

---

## 10.4 遇到 PHI：更新当前定义

```java
if (i.op == Op.PHI && phiAlloca.containsKey(i)) {
    current.put(phiAlloca.get(i), i);
}
```

例如：

```llvm
%x3 = phi i32 [10, %then], [20, %else]
```

之前保存了：

```java
phiAlloca.get(phiX) == allocaX
```

所以这里相当于：

```java
current.put(allocaX, phiX);
```

表示从进入这个基本块开始，变量 `x` 的当前 SSA 值就是这条 PHI 的计算结果。

即：

```java
current = {
    x : phiX
}
```

为什么还要判断：

```java
phiAlloca.containsKey(i)
```

因为函数中可能已经存在其他来源的 PHI。

Mem2Reg 只负责管理自己为当前提升变量创建的 PHI。

---

## 10.5 遇到 LOAD：直接替换为当前值

```java
else if (
    i.op == Op.LOAD &&
    promoted.contains(i.op(0))
) {
    i.replaceAllUsesWith(
        current.get((Instruction) i.op(0))
    );

    i.erase();
}
```

假设当前状态：

```java
current = {
    x : Const.i32(10)
}
```

原始 IR：

```llvm
%a = load i32, ptr %x
%b = add i32 %a, 5
```

此时：

```java
i.op(0) = allocaX
```

查询：

```java
current.get(allocaX)
```

得到：

```java
Const.i32(10)
```

然后：

```java
i.replaceAllUsesWith(Const.i32(10));
i.erase();
```

最终：

```llvm
%b = add i32 10, 5
```

下一步 `Simplify.java` 还可以进一步将其常量折叠为 `15`。

---

## 10.6 遇到 STORE：更新当前值

```java
else if (
    i.op == Op.STORE &&
    promoted.contains(i.op(1))
) {
    current.put(
        (Instruction) i.op(1),
        i.op(0)
    );

    i.erase();
}
```

例如：

```llvm
store i32 10, ptr %x
```

对应：

```java
i.op(0) = Const.i32(10)
i.op(1) = allocaX
```

因此执行：

```java
current.put(allocaX, Const.i32(10));
```

然后删除 `store`。

再例如：

```llvm
%a = add i32 %y, 5
store i32 %a, ptr %x
```

执行：

```java
current.put(allocaX, a);
```

现在：

```java
current = {
    x : Instruction(ADD)
}
```

注意这里保存的不一定是常量，也可能是其他 SSA 计算指令。

这正是之前 `Instruction extends Value` 设计发挥作用的地方。

---

## 10.7 为什么 STORE 有副作用，这里却可以删除？

之前学习 `Dce.java` 时：

```java
case STORE -> true;
```

`STORE` 被认为有副作用。

为什么 Mem2Reg 可以直接：

```java
i.erase();
```

因为 DCE 仅凭一条 STORE 指令，无法知道它写入的内存是否会被其他地方访问。

Mem2Reg 已经通过 `isPromotable()` 完成了额外分析：

- 地址没有逃逸。
- 变量只会被直接 load/store。
- 所有针对该地址的读取都会被替换。
- 所有写入产生的逻辑效果都由 `current` 和 PHI 表示。

因此这块局部内存的实际存在已经没有必要，可以安全消除对应的 STORE。

---

# 11. 如何填充 PHI 的 incoming？

[第 119–124 行](src/main/java/impl/opt/Mem2Reg.java#L119)

```java
for (BasicBlock s : b.successors()) {
    for (Instruction phi : s.phis()) {
        Instruction alloca = phiAlloca.get(phi);

        if (alloca != null)
            phi.addIncoming(current.get(alloca), b);
    }
}
```

这里非常值得注意。

**PHI 的 incoming 是在处理它的前驱基本块结束时填写的。**

例如：

```text
           entry
           /   \
         then  else
          10    20
           \   /
           merge
          x = PHI
```

在处理完 `then` 后：

```java
current = {x: 10}
```

遍历后继：

```java
then.successors() = [merge]
```

发现 `merge` 中有对应于 `x` 的 PHI，于是：

```java
phi.addIncoming(Const.i32(10), thenBlock);
```

PHI 变成：

```llvm
%x3 = phi i32 [10, %then]
```

处理完 `else` 后：

```java
current = {x: 20}
```

执行：

```java
phi.addIncoming(Const.i32(20), elseBlock);
```

最终：

```llvm
%x3 = phi i32 [10, %then], [20, %else]
```

为什么在前驱块结束时填入？

因为只有处理完前驱块中的所有指令，才能确定离开该块时变量的最新值。

---

# 12. 为什么 rename() 同时使用 successors 和 dom.children？

这是整个 Mem2Reg 算法中最容易混淆，也是答辩时很值得准备的问题。

代码结尾存在两个循环：

```java
for (BasicBlock s : b.successors()) {
    ...
}
```

以及：

```java
for (BasicBlock c : dom.children(b)) {
    blocks.push(c);
    states.push(current);
}
```

它们使用的是两种不同的图。

考虑：

```text
           CFG                    Dominator Tree

           entry                       entry
           /   \                      /  |  \
          B     C                    B   C   D
           \   /
             D
```

对应：

```java
B.successors()      = [D]
C.successors()      = [D]

dom.children(entry) = [B, C, D]
dom.children(B)     = []
dom.children(C)     = []
```

### 使用 CFG 的地方

```java
b.successors()
```

用于为后继块的 PHI 填充来自当前控制流边的实际值。

```text
B ──► D    填入 [10, B]
C ──► D    填入 [20, C]
```

### 使用支配树的地方

```java
dom.children(b)
```

用于决定变量映射 `current` 应该传递给哪些基本块。

D 可以从 B 和 C 进入，因此不能直接继承 B 或 C 的状态。

它只能继承直接支配者 `entry` 的状态，然后通过自己开头的 PHI 建立新的变量版本。

| | CFG | 支配树 |
|---|---|---|
| 表示关系 | 可能的执行路径 | 必然的支配关系 |
| 使用方法 | `successors()` | `dom.children()` |
| Mem2Reg 中的用途 | 填充 PHI incoming | 传递变量当前定义 |
| 是否可能存在环 | 可以 | 不会 |

一句话概括：

**沿支配树传播变量定义，沿 CFG 的边传递 PHI 参数。**

---

# 13. 完整模拟一次 Mem2Reg

现在把整个算法串起来。

考虑：

```c
int foo(int a) {
    int x = 5;

    if (a > 0) {
        x = x + 10;
    } else {
        x = x + 20;
    }

    return x * 2;
}
```

## Step 1：原始 IR

```llvm
entry:
    %x = alloca i32
    store i32 5, ptr %x
    %cond = icmp sgt i32 %a, 0
    br i1 %cond, label %then, label %else

then:
    %v1 = load i32, ptr %x
    %v2 = add i32 %v1, 10
    store i32 %v2, ptr %x
    br label %merge

else:
    %v3 = load i32, ptr %x
    %v4 = add i32 %v3, 20
    store i32 %v4, ptr %x
    br label %merge

merge:
    %v5 = load i32, ptr %x
    %v6 = mul i32 %v5, 2
    ret i32 %v6
```

## Step 2：筛选可以提升的变量

```java
promoted = {allocaX}
```

`x` 是 `i32`，只有直接 LOAD 和 STORE，满足条件。

## Step 3：计算定义块

```java
defs = {entry, then, else}
```

支配边界：

```text
DF(entry) = {}
DF(then)  = {merge}
DF(else)  = {merge}
```

因此在 `merge` 插入 PHI。

```java
phiAlloca = {
    phiX : allocaX
}
```

## Step 4：处理 entry

初始：

```java
current = {x: 0}
```

遇到：

```llvm
store i32 5, ptr %x
```

更新：

```java
current = {x: 5}
```

删除 STORE。

## Step 5：处理 then

继承：

```java
current = {x: 5}
```

读取：

```llvm
%v1 = load i32, ptr %x
```

替换 `%v1` 为 `5`：

```llvm
%v2 = add i32 5, 10
```

遇到：

```llvm
store i32 %v2, ptr %x
```

更新：

```java
current = {x: v2}
```

随后：

```java
phiX.addIncoming(v2, thenBlock);
```

## Step 6：处理 else

同样继承 `entry` 的状态：

```java
current = {x: 5}
```

得到：

```llvm
%v4 = add i32 5, 20
```

更新：

```java
current = {x: v4}
```

随后：

```java
phiX.addIncoming(v4, elseBlock);
```

## Step 7：处理 merge

遇到 PHI：

```java
current.put(allocaX, phiX);
```

现在：

```java
current = {x: phiX}
```

将：

```llvm
%v5 = load i32, ptr %x
%v6 = mul i32 %v5, 2
```

替换为：

```llvm
%v6 = mul i32 %phiX, 2
```

实际栈遍历中各兄弟块的处理顺序可以不同。即使先处理 `merge`，也能先使用 PHI 对象，之后再由前驱补齐 incoming。

## Step 8：删除 ALLOCA

```java
for (Instruction alloca : allocas)
    alloca.erase();
```

最终 Mem2Reg 输出：

```llvm
entry:
    %cond = icmp sgt i32 %a, 0
    br i1 %cond, label %then, label %else

then:
    %v2 = add i32 5, 10
    br label %merge

else:
    %v4 = add i32 5, 20
    br label %merge

merge:
    %phiX = phi i32 [%v2, %then], [%v4, %else]
    %v6 = mul i32 %phiX, 2
    ret i32 %v6
```

再经过之前的 `Simplify.java`：

```llvm
entry:
    %cond = icmp sgt i32 %a, 0
    br i1 %cond, label %then, label %else

then:
    br label %merge

else:
    br label %merge

merge:
    %phiX = phi i32 [15, %then], [25, %else]
    %v6 = mul i32 %phiX, 2
    ret i32 %v6
```

Mem2Reg 使原先隐藏在内存读写中的数据依赖显式化，从而让常量折叠能够发挥作用。

---

# 14. Mem2Reg 如何处理循环？

这是另一个非常重要的情况。

考虑：

```c
int i = 0;

while (i < 10) {
    i = i + 1;
}

return i;
```

控制流图：

```text
           entry
            i=0
             │
             ▼
         ┌───────┐
    ┌───►│ head  │
    │    │ i<10  │
    │    └───┬───┘
    │      /   \
    │   true   false
    │    /       \
    │   ▼         ▼
    │  body      exit
    │  i=i+1    return i
    │    │
    └────┘
```

定义基本块：

```java
defs = {entry, body}
```

由于 `body` 中对 `i` 的新定义会沿回边重新进入 `head`：

```java
DF(body) = {head}
```

因此需要在循环头插入 PHI。

最终：

```llvm
entry:
    br label %head

head:
    %i = phi i32 [0, %entry], [%next, %body]
    %cond = icmp slt i32 %i, 10
    br i1 %cond, label %body, label %exit

body:
    %next = add i32 %i, 1
    br label %head

exit:
    ret i32 %i
```

PHI 每次执行选择的值如下：

| 进入 head 的次数 | 来源基本块 | `%i` 的值 |
|---|---|---:|
| 第一次 | entry | 0 |
| 第二次 | body | 1 |
| 第三次 | body | 2 |
| ... | body | ... |
| 第十一次 | body | 10 |

这里形成：

```text
        ┌────────────────────┐
        │                    │
        ▼                    │
      PHI ◄── 0              │
        │                    │
        ├────► ICMP          │
        │                    │
        ▼                    │
      ADD 1 ─────────────────┘
```

这就是典型的 **Induction Variable（归纳变量）**。

你截图中最后一个文件 `PointerIv.java`，以及项目中的 `Unroll.java`，都和这种循环 SSA 结构密切相关。

---

# 15. lowerPhis() —— 为什么最后又将 PHI 转回内存？

[第 137–173 行](src/main/java/impl/opt/Mem2Reg.java#L137)

这个方法是你们项目中非常有特色的部分。

前面刚刚花了大量精力将内存变量提升成 SSA，最后为什么又要插入 `alloca`、`load` 和 `store`？

需要结合 [`Optimizer.java`](src/main/java/impl/opt/Optimizer.java) 中的执行顺序理解：

```java
Cfg.removeUnreachable(f);
PromoteGlobals.run(f);
Mem2Reg.run(f);

Simplify.run(f);
Cfg.simplify(f);

// 一系列中端优化
...

OffsetGeps.run(f);
PointerIv.run(f);

Mem2Reg.lowerPhis(f);
```

`Mem2Reg.run()` 在中端优化开始时执行。

`Mem2Reg.lowerPhis()` 在所有主要优化结束后执行。

两者的目的不同：

| 方法 | 阶段 | 目的 |
|---|---|---|
| `run()` | 优化前期 | 构造 SSA，方便后续分析和优化 |
| `lowerPhis()` | 优化后期 | 针对 clang -O0 的代码生成特点，尝试降低 PHI 边复制开销 |

这是针对项目后端环境设计的启发式优化，实际收益需要通过性能测试判断。

---

## 15.1 将 PHI 转换成临时栈变量

例如：

```llvm
then:
    br label %merge

else:
    br label %merge

merge:
    %x = phi i32 [10, %then], [20, %else]
    ret i32 %x
```

可以转换成：

```llvm
entry:
    %slot = alloca i32
    ...

then:
    store i32 10, ptr %slot
    br label %merge

else:
    store i32 20, ptr %slot
    br label %merge

merge:
    %x = load i32, ptr %slot
    ret i32 %x
```

即每个前驱块在离开之前将对应的 incoming 值写入同一个私有栈槽，汇合块再读取它。

```text
         PHI 形式                   降低后的形式

       then    else                then     else
        10      20               store 10  store 20
          \    /                    \       /
           ▼  ▼                      ▼     ▼
           PHI                         slot
            │                           │
            ▼                          LOAD
           RET                          │
                                       RET
```

---

## 15.2 判断是否只有前向边

```java
Set<BasicBlock> seen = new HashSet<>();
boolean forward = true;

for (BasicBlock b : f.blocks) {
    seen.add(b);

    if (b.successors().stream().anyMatch(seen::contains))
        forward = false;
}
```

如果当前基本块的后继已经在函数的块列表中被访问过，就意味着出现了一条指向之前基本块的边，或者自环。

例如：

```text
entry → head → body
          ▲      │
          └──────┘
```

那么：

```java
forward = false
```

`forward == true` 可以保证按照当前块排列方式，所有边都指向后面的基本块，因此没有循环。

反过来，一个没有循环的 CFG 也可能因为块排列顺序而得到 `false`，所以这是保守判断。

---

## 15.3 为什么只处理一个 PHI 的基本块？

```java
if (b.firstNonPhi() != 1) continue;
```

回顾 `BasicBlock.java`：

```java
firstNonPhi()
```

返回第一条非 PHI 指令的下标，相当于基本块开头 PHI 的数量。

例如：

```text
[PHI, ADD, RET]       → 1
[PHI, PHI, ADD, RET]  → 2
[ADD, RET]            → 0
```

因此这里只处理恰好包含一条 PHI 的基本块。

目的是限制额外创建的栈槽数量和内存访问开销。

---

## 15.4 为什么跳过某些条件分支？

```java
if (
    !p.targets.contains(b) &&
    p.targets.stream().allMatch(
        t -> t.terminator().op == Op.CONDBR
    )
) continue;
```

考虑：

```text
        A          B
       / \        / \
      X   \      /   Y
           ▼    ▼
            merge
```

假设在 A 和 B 的终结指令前面分别插入 STORE。

即使 A 最终跳转到 X，也会执行为 `merge` 准备的 STORE。

这叫作 speculative store，即某些路径上并不需要的预先写入。

由于栈槽是新建的私有空间，这里的额外写入通常不会改变原程序的结果，但会增加运行时成本。

因此当不存在自环，且所有前驱都是条件跳转时，当前实现选择跳过这种优化。

---

## 15.5 创建栈槽与 LOAD

```java
Instruction slot = Instruction.alloca(p.ty.text);

f.entry().insert(0, slot);

Instruction load = Instruction.load(p.ty, slot);
```

创建：

```llvm
%slot = alloca i32
%value = load i32, ptr %slot
```

这里支持：

```java
Ty.I32
Ty.PTR
```

随后：

```java
Instruction user =
    p.users.size() == 1 ? p.users.get(0) : null;
```

如果整个函数只有前向边，且该 PHI 只有一个非 PHI 使用位置：

```java
if (forward && user != null && user.op != Op.PHI)
    user.block.insertBefore(user, load);
else
    b.insert(b.firstNonPhi(), load);
```

就将 LOAD 尽可能放在使用它的位置之前。

否则放在原 PHI 区域之后。

最后替换全部引用：

```java
p.replaceAllUsesWith(load);
```

---

## 15.6 在前驱块插入 STORE

```java
for (int k = 0; k < p.numOps(); k++) {
    BasicBlock pred = p.targets.get(k);

    pred.insertBefore(
        pred.terminator(),
        Instruction.store(p.op(k), slot)
    );
}

p.erase();
```

例如原来的 PHI：

```llvm
%x = phi i32 [10, %A], [20, %B]
```

对应：

```java
p.op(0) = 10
p.op(1) = 20

p.targets.get(0) = A
p.targets.get(1) = B
```

分别在 A 和 B 的终结指令之前插入：

```llvm
store i32 10, ptr %slot
```

以及：

```llvm
store i32 20, ptr %slot
```

最后删除 PHI。

---

# 16. 算法复杂度

定义：

- $V$：基本块数量。
- $E$：控制流边数量。
- $N$：指令数量。
- $K$：能够提升的变量数量。
- $P$：插入的 PHI 数量。

项目中几个主要阶段的开销：

| 阶段 | 主要开销 |
|---|---|
| 筛选 alloca | 遍历入口指令和 alloca 的使用者 |
| 构建支配树 | 由 `DomTree.java` 的实现决定 |
| 插入 PHI | 对每个变量迭代遍历相关支配边界 |
| SSA 重命名 | 遍历支配树、指令和 PHI incoming |
| 复制状态 | 每个基本块复制当前变量映射 |

你们的 `rename()` 有一个值得注意的实现特点：

```java
new HashMap<>(states.pop())
```

每处理一个基本块就复制一份变量映射。

如果有 $V$ 个基本块和 $K$ 个被提升的变量，那么仅状态复制就需要：

$$O(VK)$$

的时间开销。

这个实现的优点是代码比较直观，容易保证不同分支之间的状态独立。传统的变量版本栈实现可以避免大量映射复制，但需要更精细地管理进入和离开支配树节点时的状态恢复。

另外，你们当前的 PHI 插入算法没有通过变量活跃性分析过滤插入位置，因此可能插入一些最终没有使用者的 PHI，后续由 `Simplify` 和 `Dce` 清理。

---

# 17. 总结：你负责这部分最需要掌握什么？

如果你要准备这个项目的答辩，`Mem2Reg.java` 最重要的是掌握以下五个问题。

### Q1：为什么需要 Mem2Reg？

将局部变量的内存读写转换为 SSA 值之间的直接引用，减少内存访问，并为常量传播、公共子表达式消除、循环优化等提供基础。

### Q2：哪些变量能够被提升？

当前项目支持入口基本块中分配的 `i32` 局部变量，并且它们的地址只能被直接 LOAD 和 STORE 使用，不能发生地址逃逸。

### Q3：如何确定 PHI 的插入位置？

收集每个变量所有 STORE 所在的定义基本块，通过迭代支配边界（IDF）计算需要插入 PHI 的位置。由于新 PHI 也是新的变量定义，需要继续计算其支配边界。

### Q4：如何完成 SSA 重命名？

沿支配树遍历，维护每个原始变量当前对应的 SSA 值：

| 遇到的指令 | 操作 |
|---|---|
| PHI | `current[x] = phi` |
| STORE | `current[x] = value`，删除 STORE |
| LOAD | 使用 `current[x]` 替换 LOAD，删除 LOAD |
| 基本块结束 | 为后继块的 PHI 填充 incoming |
| 全部处理结束 | 删除原始 ALLOCA |

### Q5：为什么最后还需要 lowerPhis？

SSA 方便中端优化，但目标环境使用 `clang -O0`。为了尝试减少部分 PHI 带来的边复制成本，项目在主要优化完成后，选择性地将部分 PHI 转换成私有栈槽读写。

---

**整个 Mem2Reg 最核心的算法可以浓缩成下面这张图：**

```text
                         Mem2Reg
                            │
             ┌──────────────┴──────────────┐
             ▼                             ▼
       PHI Placement                SSA Renaming
         放置 PHI                    SSA 重命名
             │                             │
       收集定义块                    遍历支配树
             │                             │
       计算支配边界                  维护 current
             │                             │
       迭代插入 PHI             ┌──────────┼──────────┐
             │                  ▼          ▼          ▼
             │                 LOAD       STORE      PHI
             │                 替换       更新值     新定义
             │                  └──────────┼──────────┘
             │                             │
             └──────────────┬──────────────┘
                            ▼
                    填充 PHI incoming
                            │
                            ▼
                    删除内存读写指令
                            │
                            ▼
                         SSA IR
```

其中最关键的一句话就是：

**通过迭代支配边界确定在哪里插入 PHI，沿支配树传播当前变量定义，沿控制流边填写 PHI 的输入。**

下一个文件 `DomTree.java` 就是为这个算法提供理论和数据结构支持的模块。理解了它之后，你会更加清楚为什么 `dom.frontiers()` 能够确定 PHI 的位置，以及为什么 `rename()` 必须按照支配关系传递变量状态。

我只修改了 [Mem2Reg.java](src/main/java/impl/opt/Mem2Reg.java)，主要有三处。

## 1. 新增 `latchUse()` 方法

[第 143 行](src/main/java/impl/opt/Mem2Reg.java#L143)，用于识别可以优化的双基本块循环。

```text
       entry
         │
         ▼
    ┌─ head (φ)
    │    │
    │    ▼
    └─ latch
         │
         ▼
        exit
```

要求满足：

- φ 有两个 incoming value。
- φ 有且仅有两次使用。
- 循环头 `head` 和回边块 `latch` 各使用一次。
- `latch` 的唯一前驱是 `head`。
- `latch` 中使用 φ 的指令不能是另一个 φ。

满足条件就返回 `latch` 中使用该 φ 的指令，否则返回 `null`。

## 2. 放宽 `lowerPhis()` 的跳过条件

[第 187 行](src/main/java/impl/opt/Mem2Reg.java#L187)。

**原来：**

```java
if (
    !p.targets.contains(b) &&
    p.targets.stream().allMatch(t -> t.terminator().op == Op.CONDBR)
) continue;
```

如果所有前驱都是条件跳转，且当前块没有自环，就直接跳过。

**现在：**

```java
Instruction reloadUser = null;
if (
    !p.targets.contains(b) &&
    p.targets.stream().allMatch(t -> t.terminator().op == Op.CONDBR)
) {
    reloadUser = latchUse(p, preds);
    if (reloadUser == null) continue;
}
```

增加了一次判断，符合上述双基本块循环结构的 φ 也可以进行降级。

## 3. 在回边块额外插入一次 LOAD

[第 207 行](src/main/java/impl/opt/Mem2Reg.java#L207)，这是性能提升的关键。

```java
if (reloadUser != null) {
    Instruction reload = Instruction.load(p.ty, slot);
    reloadUser.block.insertBefore(reloadUser, reload);
    reloadUser.replaceOperand(p, reload);
}
p.replaceAllUsesWith(load);
```

以 `b13` 为例，简化后的 IR 变化如下。

**修改前：**

```llvm
head:
    %d = phi i32 [2, %entry], [%next, %latch]
    %rem = srem i32 %x, %d

latch:
    %next = add i32 %d, 1
```

**修改后：**

```llvm
entry:
    %slot = alloca i32
    store i32 2, ptr %slot

head:
    %d = load i32, ptr %slot
    %rem = srem i32 %x, %d

latch:
    %d2 = load i32, ptr %slot
    %next = add i32 %d2, 1
    store i32 %next, ptr %slot
```

### 为什么要额外插入一次 LOAD？

如果两个基本块共用同一个 `%d`，LLVM 在 `-O0` 下可能为了跨基本块传递 `%d`，额外创建临时栈槽。

现在两个基本块分别从同一个原始栈槽读取，消除了这部分跨基本块的数据传递开销。

虽然 IR 多了一条 `load`，实际生成的汇编反而减少了栈读写。

---

**总结：保留原有的 SSA 构建算法，只在最后的 φ 降级阶段，增加对双基本块循环的优化。**

`promote()`、`rename()`、支配树和支配边界都没有修改。