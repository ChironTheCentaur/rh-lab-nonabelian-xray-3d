# 3D Non-Abelian X-Ray Transform: Curved Smooth Matrix Pestov, Global Real-Analytic Gauge Equivalence & `SU(2)` Witness (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of the non-Abelian X-ray transform for matrix and Banach-algebra connections and Higgs fields:

1. **`nonabelian_smooth_curved_2d_gauge_equiv`** — Smooth curved 2D matrix Pestov energy identity & boundary-fixing gauge equivalence `g|_{∂Q_L} = 1` under `K ≤ 0` and `C_P * naSmoothMeffSq M_μ M_A M_Φ < 1` (zero real-analyticity, zero unitarity).
2. **`nonabelian_smooth_3d_cube_gauge_equiv`** — 3D cube slice gluing along every `y`-line into a single global boundary-fixing gauge `g|_{∂Q_L³} = 1` intertwining `(A₀, A₁, A₂, Φ)` everywhere on `[-L/2, L/2]³`.
3. **`nonabelian_global_analytic_gauge_equiv_nd`** — Global real-analytic non-Abelian X-ray gauge equivalence in any dimension `d ≥ 2` over general Banach algebras `R` with zero smallness.
4. **`nonabelian_su2_unitary_scattering_witness`** — Concrete non-commuting `su(2) ⊂ End_ℝ(ℝ⁴)` connection/Higgs pair with unitary parallel transport and identical unit-sphere scattering data for every smooth 3D cometric `G`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
