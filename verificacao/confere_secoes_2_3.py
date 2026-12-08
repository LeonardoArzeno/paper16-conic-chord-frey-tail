# Conferencia independente das Secoes 2-3 do Paper 16 (tabela de colisoes, faixa imune, cruzamentos).
import math
from fractions import Fraction

def crivo(N):
    e = bytearray([1]) * (N + 1); e[0] = e[1] = 0
    for i in range(2, int(N ** .5) + 1):
        if e[i]: e[i*i::i] = bytearray(len(e[i*i::i]))
    return e

def h(k):  # numero de pares 2 <= q <= r com q r = k
    return sum(1 for q in range(2, math.isqrt(k) + 1) if k % q == 0)

for z in (100, 300, 1000):
    pr = crivo(z * z + 2)
    I = [n for n in range(z + 1, z * z) if n % 6 == 0]
    hm = {n: h(n - 1) for n in I}; hp = {n: h(n + 1) for n in I}
    Pm = sum(1 for n in I if pr[n - 1]); Pp = sum(1 for n in I if pr[n + 1])
    Dm = sum(max(hm[n] - 1, 0) for n in I); Dp = sum(max(hp[n] - 1, 0) for n in I)
    Dx = sum(1 for n in I if hm[n] >= 1 and hp[n] >= 1)
    PP = sum(1 for n in I if pr[n - 1] and pr[n + 1])
    SH = sum(hm[n] + hp[n] for n in I)
    ok1 = PP + SH == len(I) + Dm + Dp + Dx
    ok2 = PP + len(I) == Pm + Pp + Dx
    print(f"z={z}: |I|={len(I)} sumH={SH} Hbar={SH/len(I):.3f} P-={Pm} P+={Pp} D-={Dm} D+={Dp} Dx={Dx} PP={PP} identidades={ok1},{ok2}")

# faixa imune em z = 1000: S(z^{2/3}) inter (z, z^{4/3})
z = 1000; y = round(z ** (2/3)); pr = crivo(z * z + 2)
pequenos = [p for p in range(2, y + 1) if pr[p]]
S = [n for n in range(z + 1, 10 ** 4) if n % 6 == 0 and all((n*n - 1) % p for p in pequenos)]
print(f"faixa (z, z^4/3), z=1000, y={y}: |S|={len(S)}, gemeos={sum(1 for n in S if pr[n-1] and pr[n+1])}")

# cruzamentos de cordas cruzadas, 6 | n <= 50000
tot = 0; maxy = Fraction(0); arg = None; inter = True
for n in range(6, 50001, 6):
    L = [(q, (n - 1) // q) for q in range(2, math.isqrt(n - 1) + 1) if (n - 1) % q == 0]
    R = [(q, (n + 1) // q) for q in range(2, math.isqrt(n + 1) + 1) if (n + 1) % q == 0]
    for q1, r1 in L:
        for q2, r2 in R:
            tot += 1
            inter &= (q1 - q2) * (r1 - r2) < 0
            d = Fraction(r1 - q1, 2) - Fraction(r2 - q2, 2)
            ys = abs(1 / d)
            if ys > maxy: maxy, arg = ys, (n, (q1, r1), (q2, r2))
print(f"pares cruzados 6|n<=50000: {tot}, todos intercalados={inter}, max|y*|={float(maxy):.6f} em {arg}")
