# Quantitative Cube-Rigidity Stability, Sharp Mean-Width Covering Regimes, and Exact Minkowski Shadow-Boundary Gaps for Hadwiger's Conjecture in Three Dimensions

**Author:** Lluis Eriksson
**Target Preprint:** Dror Aiger, Sariel Har-Peled, and Goran Žužić, *Hadwiger's Covering Conjecture in Three Dimensions* (`arXiv:2611.32334v2`, Nov 2026)
**Licenses:** MIT (code, Lean 4 proofs, certificates) / CC-BY-4.0 (manuscript, figures)

## Main Contributions

1. **Theorem 1 (Quantitative Cube-Rigidity Stability, Explicit Shadow Homothety Ratio, and Exact $d$-Dimensional Generalizations):**
   - Upgrades the qualitative cube-rigidity theorem of Aiger–Har-Peled–Žužić (`Theorem 5.3`) to the **exact quantitative stability inequality** via two disjoint antipodal spherical caps (`Eq. (2.2)`):
     $$\eta(K) := 12 - 8\int_{S^2} h_{\widetilde{S}}\, d\tilde{\sigma} \;\ge\; \frac{1}{9}\, d_H(\widetilde{S}, Z)^3 \;\ge\; \frac{1}{9}\Bigl(\max_{t\in[r]}\sum_{s=1}^r \tilde{c}_s |\langle \tilde{v}_s,\tilde{v}_t\rangle|(1 - |\langle \tilde{v}_s,\tilde{v}_t\rangle|)\Bigr)^3,$$
     yielding an explicit shadow-boundary homothety factor $\lambda_\Sigma \le \max(\frac{1}{2}, 1 - \eta(K)/24) \le \max(\frac{1}{2}, 1 - d_H(\widetilde{S}, Z)^3/216) < 1$ for every non-parallelepiped convex body $K \subset \mathbb{R}^3$.
   - Generalizes both `Lemma 3.4` (dimension-independent curve-length threshold $L_S(\gamma) < 2$ via $(d+1)$-point telescoping + Helly in $\mathbb{R}^d$) and `Theorem 5.3` ($\int_{S^{d-1}} h_{\widetilde{S}}\, d\tilde{\sigma}_{d-1} \le d\,\kappa_d = \frac{d\,\Gamma(d/2)}{\sqrt{\pi}\,\Gamma((d+1)/2)}$ with parallelepiped equality) verbatim to **every dimension $d \ge 2$**.
2. **Theorem 2 (Sharp Mean-Width Covering Ladder & Exact Minkowski-over-Euclidean Gaps Across 11 Canonical 3D Bodies):**
   - Establishes the sharp mean-width covering ladder $8\int_{S^2} h_{\widetilde{S}}\, d\tilde{\sigma} < 2m \implies c(K) \le 2 + m$ (so $\int h_{\widetilde{S}} < 5/4 \implies c(K) \le 7$ unconditionally).
   - Evaluates Euclidean $8\int h_{\widetilde{S}}$ across all 11 canonical 3D bodies (all 5 Platonic solids, cuboctahedron, rhombic dodecahedron, truncated octahedron $\Pi_3$, hexagonal prism, cylinder, and unit ball $B^3$) and exact Minkowski `Lemma 6.4(iii)` averages on all 10 polytopes/ball: proving strict Minkowski-over-Euclidean regime jumps on the regular octahedron ($c \le 8 \to c \le 7$), regular tetrahedron and cuboctahedron ($c \le 8 \to c \le 6$), and unit ball $B^3$ (exact $4/\pi$ outer-polytope zig-zagging gap between $8$ and smooth equator $2\pi$), plus the exact dodecahedron--icosahedron ordering reversal ($\overline{L}_S \approx 8.0767 < 8.6134$ vs. Euclidean $9.4947 > 9.2204$).
3. **Theorem 3 (Unconditional Sharpness of $L_S < 2$, Universal Zero-Variance Zonotope Theorem, and Exact $\varepsilon$-Rounded Cube Transition):**
   - Proves that the curve-length threshold $L_S(\gamma) < 2$ is unconditionally sharp for every convex body $K \subset \mathbb{R}^d$ ($d \ge 2$).
   - Proves the **Universal Zero-Variance Zonotope Theorem**: for every 3D zonotope $Z = \sum_{i=1}^k [-z_i, z_i]$, every generic shadow boundary $\Sigma(Z, w)$ crosses each zone twice ($2k$ edges) with **pointwise constant** $S$-length $L_Z(\Sigma(Z, w)) \equiv 4\sum_{i=1}^k \|z_i\|_Z$ (zero variance!), unifying the cube ($12$), hexagonal prism ($10$), rhombic dodecahedron ($8$), and truncated octahedron ($8$).
   - Evaluates the $\varepsilon$-rounded cube $K_\varepsilon = (1-\varepsilon)[-1,1]^3 + \varepsilon B^3$ in John's position ($8\int h_{K_\varepsilon} = 12 - 4\varepsilon$, $\eta = 4\varepsilon$), pinpointing the exact covering jump $c \le 8 \to c \le 7$ at $\varepsilon > 1/2$.

## Verification & Reproduction

```bash
lean -DwarningAsError=true lean/Hadwiger3DSharpStability.lean
python verification/verify_hadwiger_3d.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
```

## AI Disclosure
Google Antigravity assisted with spherical-cap stability bounds, zonotope shadow-boundary analysis, pure-integer outward-rounded rational interval verification, Lean 4 formalization, and manuscript drafting. All mathematical proofs, certificates, and claims were audited and verified by Lluis Eriksson.
