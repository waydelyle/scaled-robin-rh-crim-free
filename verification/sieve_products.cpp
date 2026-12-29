// Segmented odd-only Eratosthenes sieve up to 1,400,000,000 with GMP block products
// and explicit downward truncation to 384-bit mantissas for outward Arb enclosures.
#include <gmp.h>
#include <cstdio>
#include <cstdint>
#include <vector>

struct accumulator {
    mpz_t z;
    long exponent = 0;
    accumulator() { mpz_init_set_ui(z, 1); }
    ~accumulator() { mpz_clear(z); }
    void multiply(unsigned long n) {
        mpz_mul_ui(z, z, n);
        if (mpz_sizeinbase(z, 2) > 640) {
            unsigned long shift = mpz_sizeinbase(z, 2) - 384;
            mpz_fdiv_q_2exp(z, z, shift);
            exponent += shift;
        }
    }
    void emit() { gmp_printf(" %Zd %ld", z, exponent); }
};

int main() {
    std::vector<int> bounds;
    int x;
    while (scanf("%d", &x) == 1) {
        if (x < 3 || x > 1400000000 || (!bounds.empty() && x <= bounds.back())) return 2;
        bounds.push_back(x);
    }
    if (bounds.empty()) return 3;

    accumulator primorial, sigma;
    primorial.multiply(2);
    sigma.multiply(3);
    int total = 1;

    std::vector<long long> next, step;
    size_t pos = 0;
    constexpr int span = 65536;

    for (long long low = 3; pos < bounds.size(); low += span) {
        std::vector<unsigned char> composite(span / 2, 0);
        auto mark = [&](size_t k) {
            while (next[k] < low + span) {
                composite[(next[k] - low) / 2] = 1;
                next[k] += step[k];
            }
        };
        for (size_t k = 0; k < step.size(); ++k) mark(k);
        for (long long p = low; p < low + span; p += 2) {
            if (!composite[(p - low) / 2]) {
                ++total;
                primorial.multiply(static_cast<unsigned long>(p));
                sigma.multiply(static_cast<unsigned long>(p + 1));
                if (p * p <= bounds.back()) {
                    next.push_back(p * p);
                    step.push_back(2 * p);
                    mark(step.size() - 1);
                }
            }
            while (pos < bounds.size() && bounds[pos] <= p + 1) {
                printf("%d %d", bounds[pos++], total);
                primorial.emit();
                sigma.emit();
                puts("");
            }
            if (pos == bounds.size()) return 0;
        }
    }
    return 0;
}
