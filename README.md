# Minimum cancellation for the eight-symbol switch

[Four-page paper](crossing-designs.pdf) · [LaTeX](crossing-designs.tex) · [Lean proof](Crossing.lean) · [Exact calculations](check.py)

**Dynamicism Research · AI-generated research note · December 13, 2026 · No human peer review**

Suppose you have to build a 64-by-64 identity matrix from 16 signed terms. Each term is a rank-one matrix or a rank-one matrix with its second pair of indices transposed. Positive and negative entries can cancel. How much cancellation is unavoidable away from the diagonal?

**Exactly 96 units.** The classical eight-square construction cancels 224 with the same number of terms. Splitting each of eight groups of matching entries into two sets of four achieves the lower bound.

| Construction | Terms | Nonzero entries per term | Positive mass canceled off the diagonal |
|---|---:|---:|---:|
| [Eight-square identity, equation (12)](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/paper.pdf) | 16 | 64 | 224 |
| [Crossing design, §3](crossing-designs.pdf#page=3) | 16 | 16 | 96 |

## What the proof covers

The target is $X_{ijab}=[i=j][a=b]$. A term has the form $u_{ia}v_{jb}$ or $u_{ib}v_{ja}$ with arbitrary real factors. Allowing the third pairing $u_{ij}v_{ab}$ makes the question trivial.

For $N$ diagonal entries, write $N=kr+h$ with $r$ terms and $0\le h<r$. The [lower bound](crossing-designs.pdf#page=2) is

$$
C\ge r\binom{k}{2}+hk.
$$

A randomized assignment of diagonal entries to terms proves the bound. When $h=0$ and $k\ge2$, equality forces a partition into signed groups with a precise crossing rule. The paper gives an explicit construction over $\mathbb F_2^3$ and proves a [divisibility condition](crossing-designs.pdf#page=4) for the largest possible groups at a fixed even row count.

This is a fixed-term optimization problem related to [partial-transpose rank](https://arxiv.org/abs/2512.01227). The result establishes neither minimum term count nor an algorithmic speedup. The mathematics, exposition and code were produced with AI. Bibliographic priority has not been established.

## Reproduce the checks

With Python 3.10 or newer, run the following from this directory. No packages are required.

~~~sh
python3 -I -S check.py
~~~

The script expands both eight-symbol constructions using exact arithmetic and compares all 4,096 entries in each case. It also checks the partition, signs, crossing pairs and four examples of the exterior construction. The two eight-symbol rows should give $224$ and $96$ against the common bound $96$.

The Lean file uses only the standard library in Lean 4.34.1, pinned in [lean-toolchain](lean-toolchain). With that toolchain on your path, run

~~~sh
lean -DwarningAsError=true -o Crossing.olean Crossing.lean
LEAN_PATH=. leanchecker --verbose Crossing
~~~

Lean proves the integer switch identity for any crossing design, the injection of pairs into opposite groups, the exterior identity and the eight-symbol construction. In particular, `switch8_exact` proves the switch entry by entry. Together, `switch8_off_target_mass_eq` and `switch8_cancellation_mass` give total absolute off-diagonal mass 192, hence $C=96$. The lower bound over arbitrary real factors, the characterization of equality and the divisibility theorem rely on the written proofs.

To build the PDF with TeX Live, run

~~~sh
pdflatex -halt-on-error crossing-designs.tex
pdflatex -halt-on-error crossing-designs.tex
~~~

## Provenance

Hunter Bown directed the Dynamicism research project. AI systems produced the mathematics, text and code. The note has had no human peer review.
