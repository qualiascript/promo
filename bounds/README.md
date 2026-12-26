# Promo v2 bounds

For a fixed length $n$, $\mathrm{BB}(n)$ is the largest output of a halting Promo v2 word of **exactly** $n$ retained symbols evaluated with all inputs equal to `0` (empty input stream, so every `><` zeroes the current cell). See the [language specification](../PROMO.md) for the alphabet, integer procedure slots, guards, and scheduled head moves.

[Promo.Bounds](../lean/Promo/Bounds.lean) certifies an exact output for every witness in [busy-beaver.tsv](busy-beaver.tsv). Each row establishes a lower bound $\mathrm{BB}(n) \ge z$ (and a matching Kolmogorov upper bound $K(z) \le n$). Exhaustive search confirms $\mathrm{BB}(n) = n$ for $0 \le n \le 9$ and $\mathrm{BB}(10) = 11$; whether a different word of the same length can do better remains open for $n \ge 11$.

## Certified Busy Beaver witnesses (`n = 0..22`)

Starting at length 18, the certified witness outputs far more than a million decimal digits. At length 20 the certified output exceeds $2 \uparrow\uparrow 8$; at lengths 21 and 22, Promo v2's negative procedures (`-+`) and threefold static branching (`#`) yield **strictly stronger records** than Promo v1, reaching power towers of twos of heights $>16{,}379$ and $>2^{2^{65536}}+2$ respectively.

| Length | Exact output | Promo v2 witness | Credit |
| ---: | ---: | --- | --- |
| 0–9 | $n$ | `+` repeated $n$ times | alco |
| 10 | 11 | `>+<@>+++++` | alco |
| 11 | 13 | `>+<@>++++++` | alco |
| 12 | 21 | `++#+#+--#+++` | alco |
| 13 | 39 | `+#+#+#+--#+++` | alco |
| 14 | 84 | `+#+#+#+--#++++` | alco |
| 15 | 1,092 | `#++#+--<@+>#+++` | jawn |
| 16 | 265,716 | `+#+#+--#+++<+@->` | jawn |
| 17 | $3^{52}$ | `>+<@+@@+--#<#>+++` | jawn |
| 18 | $2^{2^{512}-1}$ | `>+<@+<+@@+--#<#>++` | jawn |
| 19 | $3^{(3^{3^{52}}-1)/2}$ | `>+<@+<+@@+--#<#>+++` | jawn |
| 20 | $R(4,R(1,2))$ | `>+<@#>+-->#<#++<+@->` | jawn |
| 21 | $H(8189)$ | `#-#-+>+#+#+--#++<+@->` | alco |
| 22 | $K(K(5)+1)$ | `-#-+>+#+#+#+--#++<+@->` | alco |

The `witness` and `credit` columns in [busy-beaver.tsv](busy-beaver.tsv) record each program and its contributor. The `reported_output` column stores decimal integers through length 17; starting at length 18 it uses exact symbolic expressions with `^` for exponentiation, exact integer division `/`, and the recurrences $R$, $H$, and $K$ defined below.

## How the programs work

### Lengths 15 and 16

The cell immediately to the left of the head controls dynamic calls. At length 15 the initial `#` skips on zero. The second `#` calls procedure 1 on 2. That procedure decrements to 1, then `<@` reenters main with selector 0. This time the leading `#` runs, producing 3 and leaving selector 1. The next `++#` starts a countdown from 5. During the returns the selector grows past 1, so `@` skips and each remaining `#` triples the head cell. Including the outermost return gives six iterations of $v\mapsto 3(v+1)$ from zero. [SmallRecords.lean](../lean/Promo/SmallRecords.lean) verifies the result.

At length 16 the final `<+@->` temporarily increments the selector. A positive selector makes the call skip, so `-#+++<+@->` simply triples its argument. With a zero selector the dynamic call instead invokes that tripling operation on every return. This gives $F(0)=0$ and $F(k+1)=3(F(k)+3)$. Main runs `+#` twice, producing $F(1)=9$ and then $F(10)=265716$. [Selector.lean](../lean/Promo/Selector.lean) also handles pluses after the dynamic call.

### Lengths 17–19

Let $G_m(x)=1+m+\dots+m^{x-1}$, with $G_m(0)=0$. Procedure 1 is `-#<#>` followed by $m$ pluses. A call on $x$ counts down to zero and makes one call on the cell to its left per return. For three nonnegative cells $x,y,z$ listed **from right to left**, with zeros farther left, the resulting values are

$$
mx,\quad y\,m^x,\quad z\,m^{yG_m(x)}.
$$

The prefix `>+<@` reenters main at cell 1. The inner `@` selects procedure 1 at cell 2 and leaves both cells 1 and 2 equal to $m$. In the short version, the inner `@@` sees a zero guard. The outer `@@` then acts on $(m,m+1,1)$, yielding $A=m^{(m+1)G_m(m)}$ at the output cell. For $m=3$ this is $3^{52}$.

In the longer version, `+<+@@` first produces $A$ in the inner main. The scheduled move left puts the outer main on a blank cell. Its own `+<+@@` acts on $(A,1,1)$ and produces $m^{G_m(A)}$. The two seeds are $512$ and $3^{52}$.

[Cascade.lean](../lean/Promo/Cascade.lean) proves the cell transformation for arbitrary finite rows. [Towers.lean](../lean/Promo/Towers.lean) proves the programs above and a family of length $16+m+3r$. Inserting $r$ copies of `<+@` at the end of main adds $r$ exponentiations with base $m$ in each of the two activations. The theorem `Promo.Towers.million_digits` gives $\mathrm{BB}(n)\ge 10^{1000000}$ for every $n\ge18$.

### Length 20

Procedure 1 is `->#<#++<+@->`. Consider the head cell $x$ and its right neighbor $y$, with nonnegative values and a blank cell beyond $y$. Write $g(x)=4(2^x-1)$. When $x>0$ the procedure decrements $x$, calls on $y$, then calls on the decremented $x$. Finally it adds two at the head and uses the same temporary selector increment as the length-16 program.

With a positive selector the call maps $(x,y)$ to $(2x,g(2^{x-1}y))$ for $x>0$. With a zero selector the result is $(g(x),R(x,y))$, where

$$
\begin{aligned}
 R(0,y)&=y,\\
 R(k+1,y)&=g\!\left(2^{g(k)+1}R(k,b_k(y))\right),\\
 b_0(y)&=g(y),\qquad b_k(y)=2y\quad(k>0).
\end{aligned}
$$

The length-20 witness computes $R(4, R(1, 2)) > T(8)$, where $T(1)=2$ and $T(h+1)=2^{T(h)}$. [Hyper.lean](../lean/Promo/Hyper.lean) and [HyperGrowth.lean](../lean/Promo/HyperGrowth.lean) prove termination, the exact recurrence, and the tower lower bound.

### Lengths 21–22 (Promo v2 three-mode selector records)

Promo v2's `-+` separator and threefold static call (`#` dispatching to procedure `+1` on positive cells and procedure `−1` on negative cells) turn the compact one-cell selector `-#++<+@->` (procedure `+1`) into a **three-mode engine** controlled by the cell immediately to its left:

- **Selector $\ge 1$**: `<+` raises it to $\ge 2$ (`@` skips), so procedure `+1` doubles the head cell ($x \mapsto 2x$).
- **Selector $= 0$**: `<+` raises it to $1$ (`@` calls procedure `+1` in doubling mode), so procedure `+1` computes $g(x) = 4(2^x - 1)$.
- **Selector $= -1$**: `<+` raises it to $0$ (`@` calls procedure `0`, `main`, with selector $0$!), so each recursive unwind of procedure `+1` invokes `main` in exponential mode $0$, turning $g$ into a **power tower**.

Procedure `0` starts on a zero cell, decrements it to `−1`, and uses `#` to jump into procedure `−1` (which moves right to cell `1`, leaving `−1` permanently in place as the left selector for cell `1`, and never runs again on reentry because cell `1` stays positive).

- **Length 21 (`#-#-+>+#+#+--#++<+@->`):** `main` is `#-#`, which on positive cells in mode `0` applies $x \mapsto g(g(x)-1)$. Mode `−1` therefore iterates
  $$H(0)=0,\qquad H(k+1)=g\!\left(g(H(k)+2)-1\right).$$
  Procedure `−1` (`>+#+#`) computes $H(1)=g(g(2)-1)=g(11)=8188$, increments to $8189$, and returns $H(8189) > T(16{,}379)$—beating the Promo v1 length-21 record $R(60,R(4,2))$ by more than $240\times$ in power-tower height.
- **Length 22 (`-#-+>+#+#+#+--#++<+@->`):** `main` is `-#`, which on positive cells in mode `0` applies $x \mapsto g(x-1)$. Mode `−1` therefore iterates
  $$K(0)=0,\qquad K(k+1)=g(K(k)+1).$$
  Procedure `−1` (`>+#+#+#`) computes $K(1)=4$, then $K(5) > 2^{2^{65536}} = T(6)$, and finally $K(K(5)+1) > T(T(6)+2)$—beating the Promo v1 length-22 record $R(2^{126}-3, R(124, R(5, R(1, 2))))$ by a double exponential in power-tower height.

[ThreeMode.lean](../lean/Promo/ThreeMode.lean) machine-checks both exact outputs, their power-tower lower bounds, and strict dominance theorems `Hyper.output21 < ThreeMode.output21` and `Hyper.output22 < ThreeMode.output22`.

## Kolmogorov complexity

For an integer $z$, $K(z)$ is the shortest length of a halting Promo v2 word that outputs $z$ when all inputs are `0`. Every halting length-$n$ witness for $z$ certifies $K(z) \le n$.

### Certified bounds in Lean

[Kolmogorov.lean](../lean/Promo/Kolmogorov.lean) machine-checks:

- **Uniform upper bound on $0..65{,}535$:** $K(z) \le 29$ for every unsigned 16-bit integer $0 \le z \le 65{,}535$ (`k_le_29_for_all_upto_65535`).
- **Uniform upper bound on $0..10{,}000$:** $K(z) \le 26$ for every integer $0 \le z \le 10{,}000$ (`k_le_26_for_all_upto_10000`).
- **General constructive upper bound:** a verified balanced-Horner encoder using procedure `1` $= \text{\texttt{-\#}}\,{+}^b$, `<>` as a zero-digit separator, and `@` as a trailing-minus guard before `+-`, certifying $K(z) \le \text{bestBalancedLen}(z)$ for every $z \in \mathbb{N}$ (`bestBalancedLen_kiLe`).
- **Busy Beaver duality:** $K(z) \le n$ for every row $(n, z)$ of [busy-beaver.tsv](busy-beaver.tsv) (`all_certified_kolmogorov_bounds`).

### Witness table (`0..65,535`)

[kolmogorov.tsv](kolmogorov.tsv) provides an explicit, verified Promo v2 witness (`integer`, `length`, `witness`) for all 65,536 integers $0 \le z \le 65{,}535$. Every witness has length at most **29** (median **25**, mean **24.71**; only 164 integers require length 29).

| Witness family | Rows in `kolmogorov.tsv` | Mechanism |
| --- | ---: | --- |
| Balanced-Horner (bases 2–13) | 59,974 | Repeated multiply-and-add via `-#` $+^b$ (with `@` guard on trailing `-`) |
| Self-calling Horner | 4,975 | `>`*init*`<@>` applying a Horner body twice |
| `Selector` | 489 | Dual-mode exponential/linear iteration (`<+@->`) |
| `SmallRecords` | 69 | Self-reentering selector counter (`-<@+>#` $+^m$) |
| Unary & 0-proc self-call | 16 | $+^n$ and `>+<@>` $+^k$ |
| `Cascade` & `Towers` | 10 | Multi-cell exponential cascade (`-#<#>` $+^m$) |
| Promo v2 overshoot Horner | 3 | Overshoot-terminating step `--#` $+^b$ |
