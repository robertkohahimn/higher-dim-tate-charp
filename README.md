# Higher-Dimensional Tate Conjecture, Standard Conjecture D, and Milne's Formula in All Positive Characteristics

**Author:** Minh Khoa Pham (`Independent researcher`) · **License:** CC BY 4.0  
**Preprint:** [`hexagon:2612.05009v1`](https://hexagonmath.org/abs/2612.05009)  
**Companion Paper ($d \le 3$):** [`hexagon:2612.04925v1`](https://hexagonmath.org/abs/2612.04925) ([`tate-charp-threefolds`](https://github.com/robertkohahimn/tate-charp-threefolds))

## Headline Results (From Rational Divisorial Tate & $H^2(1)$ Frobenius Semisimplicity — Unconditional under OpenAI `[Tate26]`)
1. **Engine 1 — Bloch–Srinivas + de Jong Master Theorem (Theorem 1.3 & Corollaries 1.6–1.7):** Full Tate conjecture in all codimensions, $\ell$-adic & crystalline Frobenius semisimplicity, Milne's $\widehat{\mathbb{Z}}(r)$ special-value formula at every $s \in \mathbb{Z}$, and full Standard Conjecture $D$ over algebraic extensions of $\mathbb{F}_p$ for **every smooth projective uniruled fourfold** (cubic, Gushel–Mukai in $p = 2, 3$; quartic $h^{3,1}=21$ & quintic $h^{3,1}=120$ fourfolds) and **every smooth projective Fano / RCC fivefold** in **all characteristics $p > 0$**.
2. **Engine 2 — Coniveau-$(r-1)$ Master Theorem over $\mathbb{F}_q$ (Theorem 1.4 & Corollary 1.8):** Tate conjecture & Frobenius semisimplicity on $N^{r-1} H^{2r}(X_{\overline{\mathbb{F}}_q}, \mathbb{Q}_\ell(r))$ in all dimensions; full Tate, Milne, and $D$ for smooth cubic sixfolds with smooth $5$-dimensional $F_2(X)$.
3. **Engine 3 — Hodge-Index $H^2$-Correspondence Transfer over Arbitrary Char-$p$ Fields (Theorem 1.5 & Corollaries 1.9–1.10):** Full Standard Conjecture $D$ over **every arbitrary (possibly transcendental & imperfect) char-$p$ field** for all smooth cubic fourfolds (all $p > 0$, incl. $p = 2, 3$) and **codimension-10 / all 21 codimensions** for smooth Debarre–Voisin twentyfolds $X_\sigma^3 \subset \mathrm{Gr}(3, 10)$.

## Repository Layout & Verification
- `main.tex` — Complete single-pass `amsart` manuscript.
- `anc/verify_tate_higher_dim.py` — Pure standard-library Python verification suite (**1,172 checks, 0 failures**). Run: `python3 anc/verify_tate_higher_dim.py`
- `lean/TateHigherDim.lean` & `lean/lean-toolchain` — Standalone core Lean 4.33.1 formalization (**75 proved theorems**, 13 axiom-free, zero `sorry`, zero external imports, standard axioms only). Run: `cd lean && lean TateHigherDim.lean`
