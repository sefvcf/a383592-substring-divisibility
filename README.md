# Integers divisible by every positive substring in a fixed base

**Duowen Pan (潘铎文) · 26 December 2026 · Research preprint and Lean 4 formalization**

[Full proofs in Chinese / 完整数学证明](Proof.zh.md) · [Lean theorem for integers](Arithmetic.lean) · [Verification log](Verification.txt) · [Related work](PriorArt.zh.md)

Let $B\ge 2$ be an integer. Count a positive integer $N$ if every contiguous block of its base-$B$ expansion with positive value divides $N$. Let $C_B(n)$ count such integers with exactly $n$ digits, with no restriction on the number of nonzero digits.

## Main theorem

Choose $m\ge 1$ with $B\le 2^m$. For $1\le a<B$ put $r_B(a)=a/\gcd(a,B^m)$ and let $c_r$ count digits with $r_B(a)=r$. Then

$$C_B(n+2)-C_B(n)=\sum_{r=1}^{B-1}c_r^2 \qquad(n\ge m^2+m^3).$$

The key bound is on the length **after removing all trailing zeros**. If an admissible integer has at least three nonzero digits, the length left is at most $m^2$. Each such remaining word contributes either nothing or one integer at every sufficiently large length. The two-digit contribution comes from ordered pairs of nonzero digits in the same class. The theorem gives an explicit sufficient threshold.

## Decimal case and other bases

- This proves [Rémy Sigrist's observation in OEIS A383592](https://oeis.org/A383592). Every qualifying decimal integer has one or two nonzero digits. Conversely the complete list consists of $a10^t$ and $(a10^d+b)10^t$ with $b\mid a10^d$ and $a10^{d-1}\mid b10^t$, where $1\le a,b\le9$, $d\ge1$, $t\ge0$.
- $C_{10}(n+2)-C_{10}(n)=31$ for every $n\ge5$. The four class sizes are $5,2,1,1$.
- Prime-power bases admit a closed count at all lengths. Infinitely many other bases admit exceptions to the two-digit bound. In base six the only exceptions are 523 followed by at least five zeros.
- Three specified blocks suffice for bases 2 through 13. Base 14 is the first failure of this particular test.

## Reproduce the proofs

With Lean 4.8.0 and Python 3.8+ run

~~~sh
python verify.py
~~~

The script rebuilds four modules in an empty temporary directory with `--trust=0` and checks the axiom reports of 66 named declarations. It requires only Lean's bundled libraries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

| Source | Selected declarations |
| --- | --- |
| [AllBases.lean](AllBases.lean) | `Bounds.coreBound`, `AllBases.totalSquares`, `Families.unbounded`, `total_prime_power` |
| [Arithmetic.lean](Arithmetic.lean) | `Arithmetic.arithmeticStep`, `Arithmetic.decimalArithmetic`, `Arithmetic.decimalCount` |
| [A383592.lean](A383592.lean) | `integerVersion`, `Parameters.classify`, `Parameters.threeTests` |
| [SmallBases.lean](SmallBases.lean) | `TestBoundary.decimalAgain`, `Six.classification`, `TestBoundary.leastFailure` |

Names in this table are relative to `A383592`. For the original observation alone, `lean --trust=0 A383592.lean` is sufficient.

Optional numerical checks use `python crosscheck.py`, which reads [Sigrist's table](https://oeis.org/A383592/b383592.txt) online, or `python crosscheck.py b383592.txt` with a local copy. See [the finite checks](Crosscheck.txt). No external table is used by Lean.

## Attribution and disclosure

The decimal question and observation are due to Rémy Sigrist. The binary classification was recorded by Ivan Neretin in [OEIS A175381](https://oeis.org/A175381). See [the historical notes](PriorArt.zh.md) for related work.

OpenAI Codex was used extensively for mathematical exploration, proof development, formalization, writing, and verification. This work has not been peer reviewed. The verification applies to the formal statements. No claim of priority is made.
