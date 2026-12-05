int main0() {
    int n = read();
    int total = 0;
    int i = 0;
    while (i < n) {
        int x = i % 1000;
        total = (total + __spl_pow(x, 3) % 1000003 + __spl_pow(x, 2) * 7) % 1000003;
        i = i + 1;
    }
    write(total);
    return 0;
}
