/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.ODE.LinearMatrixODE
public import MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The 3D Non-Abelian X-Ray Transform on General-Metric Geodesics (NAX3D, Rung 1)

This module builds the core analytic and algebraic engine for the **non-Abelian X-ray transform**
(parallel transport of a matrix connection `A` and Higgs field `Φ`) along the geodesic flow of a
general smooth Riemannian metric `g = G⁻¹` in dimension `d` (with `d = 3` the primary target),
over any complete real normed algebra `R` (e.g. `End_ℂ(ℂ^m)` for `GL(m, ℂ)` or `U(m)`).

## Mathematical context
On a simple 3D manifold without strictly convex foliation (shown to exist by Amar `2611.39351`
and Lam `2611.39358`, Nov 2026), gauge equivalence for the non-Abelian X-ray transform remains
open on paper. This module establishes the foundational machinery needed for the exterior-ball
isolated-contact reduction (Rung 2) and global gauge-equivalence theorems (Rung 3):

## Main results
* `NAConnection`, `atten`, `naTransport`, `naTransportInv`: smooth connection + Higgs field and
  fundamental matrix propagator along `metricFlow`, with exact invertibility (`naTransport_mul_inv`,
  `naTransportInv_mul`), cocycle law (`naTransport_add`), and unitarity (`naTransport_unitary`).
* `NAGauge`, `gaugePullback`, `naTransport_gaugePullback`, `scatteringData_gaugeInvariant`:
  exact gauge covariance along geodesic chords and invariance of boundary scattering data under
  boundary-fixing gauge transformations.
* `naQuotient_hasDerivAt`, `naQuotient_sub_one_eq_integral`: exact non-Abelian
  pseudolinearization along general-metric geodesics (`W = U₁ * U₂⁻¹` solves the linear matrix
  transport equation).
* `affine_vanish_on_open_metricSphere` (`2 ≤ d`), `naRegular_locks_gauge`,
  `naRegular_propagate_along_geodesic`: **Affine-Fibre Locking** — if a matrix transport solution
  `W` is fibre-independent on `U × A` for a nonempty open patch of directions `A` in the unit
  `G`-sphere, then `(A₂, Φ₂)` equals the gauge pullback of `(A₁, Φ₁)` on `U`, and `W - u`
  propagates identically as `0` along every geodesic segment over `U` in **all** directions.
* `normalGauge`, `normalGauge_on_hyperplane`, `normalGauge_kills_normal_component`,
  `boundaryJet_algebraic_step`, `naBoundaryJets_eq_all_orders`,
  `naFlatTransport_boundaryJets_zero`: normal-gauge construction, algebraic boundary-jet separation,
  and infinite-order boundary determination from the matrix transport PDE.
* `nonAbelian_su2_witness`: concrete non-commuting unitary `SU(2) ↪ End_ℝ(ℝ⁴)` witness
  demonstrating non-vacuity of unitary transport and boundary-fixing gauge invariance.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonAbelianXRay3D

open Real Metric Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace NNReal BigOperators
open MathlibExt.Analysis.ODE.LinearMatrixODE
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/-! ## Section 1: Connections, Higgs fields, and general-metric parallel transport -/

/-- A smooth matrix/algebra-valued connection `A` (1-form, linear in velocity) and Higgs field `Φ`
(0-form) on `ℝ^d`. -/
structure NAConnection (d : ℕ) (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] where
  A : Ed d → Ed d →L[ℝ] R
  Φ : Ed d → R
  smoothA : ContDiff ℝ (⊤ : ℕ∞) A
  smoothΦ : ContDiff ℝ (⊤ : ℕ∞) Φ

/-- Attenuation `A(x, G(x) ξ) + Φ(x)` evaluated at phase-space point `q = (x, ξ)` for cometric `G`
(since the geodesic velocity in Hamiltonian form is `ẋ = G(x) ξ`). -/
noncomputable def atten {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (G : Ed d → Ed d →L[ℝ] Ed d) (C : NAConnection d R) (q : Phase d) : R :=
  C.A q.1 (G q.1 q.2) + C.Φ q.1

section Transport

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀)

/-- Attenuation pulled back along the geodesic trajectory `t ↦ metricFlow hG hR t q`. -/
noncomputable def attenAlong (C : NAConnection d R) (q : Phase d) (s : ℝ) : R :=
  atten G C (metricFlow hG hR s q)

omit [CompleteSpace R] in
lemma continuous_atten (hG : IsCometric G) (C : NAConnection d R) : Continuous (atten G C) := by
  unfold atten
  have hGcont : Continuous (fun q : Phase d => G q.1 q.2) :=
    (hG.smooth.continuous.comp continuous_fst).clm_apply continuous_snd
  have hAcont : Continuous (fun q : Phase d => C.A q.1 (G q.1 q.2)) :=
    (C.smoothA.continuous.comp continuous_fst).clm_apply hGcont
  exact hAcont.add (C.smoothΦ.continuous.comp continuous_fst)

omit [CompleteSpace R] in
lemma continuous_attenAlong (C : NAConnection d R) (q : Phase d) :
    Continuous (attenAlong hG hR C q) := by
  have hflow : Continuous (fun s : ℝ => metricFlow hG hR s q) :=
    (metricFlow_contDiff hG hR 0).continuous.comp (continuous_const.prodMk continuous_id)
  exact (continuous_atten hG C).comp hflow

/-- **Non-Abelian parallel transport propagator** along the geodesic `metricFlow hG hR · q`:
solves `U'(t) = -(A(x(t), ẋ(t)) + Φ(x(t))) * U(t)`, `U(0) = 1`. -/
noncomputable def naTransport (C : NAConnection d R) (q : Phase d) (t : ℝ) : R :=
  peanoBaker (attenAlong hG hR C q) t

/-- **Inverse parallel transport propagator** along `metricFlow hG hR · q`:
solves `V'(t) = V(t) * (A(x(t), ẋ(t)) + Φ(x(t)))`, `V(0) = 1`. -/
noncomputable def naTransportInv (C : NAConnection d R) (q : Phase d) (t : ℝ) : R :=
  peanoBakerInv (attenAlong hG hR C q) t

omit [CompleteSpace R] in
@[simp] theorem naTransport_zero (C : NAConnection d R) (q : Phase d) :
    naTransport hG hR C q 0 = 1 := peanoBaker_zero _

omit [CompleteSpace R] in
@[simp] theorem naTransportInv_zero (C : NAConnection d R) (q : Phase d) :
    naTransportInv hG hR C q 0 = 1 := peanoBakerInv_zero _

theorem naTransport_hasDerivAt (C : NAConnection d R) (q : Phase d) (t : ℝ) :
    HasDerivAt (naTransport hG hR C q)
      (-atten G C (metricFlow hG hR t q) * naTransport hG hR C q t) t :=
  peanoBaker_hasDerivAt (continuous_attenAlong hG hR C q) t

theorem naTransportInv_hasDerivAt (C : NAConnection d R) (q : Phase d) (t : ℝ) :
    HasDerivAt (naTransportInv hG hR C q)
      (naTransportInv hG hR C q t * atten G C (metricFlow hG hR t q)) t :=
  peanoBakerInv_hasDerivAt (continuous_attenAlong hG hR C q) t

theorem naTransportInv_mul (C : NAConnection d R) (q : Phase d) (t : ℝ) :
    naTransportInv hG hR C q t * naTransport hG hR C q t = 1 :=
  peanoBakerInv_mul_peanoBaker (continuous_attenAlong hG hR C q) t

theorem naTransport_mul_inv (C : NAConnection d R) (q : Phase d) (t : ℝ) :
    naTransport hG hR C q t * naTransportInv hG hR C q t = 1 :=
  peanoBaker_mul_peanoBakerInv (continuous_attenAlong hG hR C q) t

/-- **Cocycle law along the geodesic flow:**
`U(s + t; q) = U(t; φ_s q) * U(s; q)`. -/
theorem naTransport_add (C : NAConnection d R) (q : Phase d) (s t : ℝ) :
    naTransport hG hR C q (s + t) =
      naTransport hG hR C (metricFlow hG hR s q) t * naTransport hG hR C q s := by
  have hshift : (fun r => attenAlong hG hR C q (r + s)) =
      attenAlong hG hR C (metricFlow hG hR s q) := by
    funext r
    simp [attenAlong, metricFlow_add]
  simpa [naTransport, hshift] using peanoBaker_cocycle (continuous_attenAlong hG hR C q) s t

/-- **Unitary parallel transport:** if `A` and `Φ` are skew-adjoint everywhere, then
`naTransport` takes values in the unitary group of `R`. -/
theorem naTransport_unitary [StarRing R] [ContinuousStar R] [StarModule ℝ R]
    (C : NAConnection d R)
    (hA : ∀ x v, star (C.A x v) = -C.A x v) (hΦ : ∀ x, star (C.Φ x) = -C.Φ x)
    (q : Phase d) (t : ℝ) :
    star (naTransport hG hR C q t) * naTransport hG hR C q t = 1 ∧
      naTransport hG hR C q t * star (naTransport hG hR C q t) = 1 := by
  refine peanoBaker_unitary (continuous_attenAlong hG hR C q) (fun s => ?_) t
  simp only [attenAlong, atten, star_add, hA, hΦ, neg_add]

/-! ## Section 2: Gauge transformations and scattering-data invariance -/

/-- A smooth invertible gauge transformation `u : ℝ^d → GL(R)`. -/
structure NAGauge (d : ℕ) (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] where
  u : Ed d → R
  uInv : Ed d → R
  smoothU : ContDiff ℝ (⊤ : ℕ∞) u
  smoothUInv : ContDiff ℝ (⊤ : ℕ∞) uInv
  mul_inv : ∀ x, u x * uInv x = 1
  inv_mul : ∀ x, uInv x * u x = 1

/-- Gauge pullback `g^* (A, Φ) = (u⁻¹ du + u⁻¹ A u, u⁻¹ Φ u)`. -/
noncomputable def gaugePullback (g : NAGauge d R) (C : NAConnection d R) : NAConnection d R where
  A x :=
    (ContinuousLinearMap.mul ℝ R (g.uInv x)).comp (fderiv ℝ g.u x) +
      ((ContinuousLinearMap.mul ℝ R).flip (g.u x)).comp
        ((ContinuousLinearMap.mul ℝ R (g.uInv x)).comp (C.A x))
  Φ x := g.uInv x * C.Φ x * g.u x
  smoothA := by
    have hmul : ContDiff ℝ (⊤ : ℕ∞) (ContinuousLinearMap.mul ℝ R) :=
      (ContinuousLinearMap.mul ℝ R).contDiff
    have hL : ContDiff ℝ (⊤ : ℕ∞) (fun x => ContinuousLinearMap.mul ℝ R (g.uInv x)) :=
      hmul.comp g.smoothUInv
    have hRmul : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ContinuousLinearMap.mul ℝ R).flip (g.u x)) :=
      ((ContinuousLinearMap.mul ℝ R).flip).contDiff.comp g.smoothU
    have hdu : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g.u) :=
      g.smoothU.fderiv_right (by simp)
    exact (hL.clm_comp hdu).add (hRmul.clm_comp (hL.clm_comp C.smoothA))
  smoothΦ := (g.smoothUInv.mul C.smoothΦ).mul g.smoothU

omit [CompleteSpace R] in
@[simp] lemma gaugePullback_A_apply (g : NAGauge d R) (C : NAConnection d R) (x v : Ed d) :
    (gaugePullback g C).A x v = g.uInv x * fderiv ℝ g.u x v + g.uInv x * C.A x v * g.u x := by
  simp [gaugePullback]

omit [CompleteSpace R] in
@[simp] lemma gaugePullback_Φ_apply (g : NAGauge d R) (C : NAConnection d R) (x : Ed d) :
    (gaugePullback g C).Φ x = g.uInv x * C.Φ x * g.u x := rfl

/-- **Gauge covariance of non-Abelian parallel transport along a geodesic chord:**
if `q` lies on the energy band `H ∈ [3/8, 5/8]` and the geodesic stays in `closedBall 0 R₀`
on `Icc a b` (containing `0`), then
`U_{g^* C}(t; q) = u(x(t))⁻¹ * U_C(t; q) * u(x(0))` for all `t ∈ Icc a b`. -/
theorem naTransport_gaugePullback (g : NAGauge d R) (C : NAConnection d R)
    {q : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hin : ∀ s ∈ Icc a b, ‖(metricFlow hG hR s q).1‖ ≤ R₀) :
    ∀ t ∈ Icc a b,
      naTransport hG hR (gaugePullback g C) q t =
        g.uInv (metricFlow hG hR t q).1 * naTransport hG hR C q t * g.u q.1 := by
  set x : ℝ → Ed d := fun s => (metricFlow hG hR s q).1
  set v : ℝ → Ed d := fun s => G (x s) (metricFlow hG hR s q).2
  have hgu : ∀ s ∈ Icc a b, HasDerivAt (fun r => g.u (x r)) (fderiv ℝ g.u (x s) (v s)) s :=
    fun s hs => by
      have hx := metricFlow_velocity hG hR hq (hin s hs)
      exact (g.smoothU.differentiable (by simp) (x s)).hasFDerivAt.comp_hasDerivAt s hx
  have hres := peanoBaker_gauge_Icc h0
    (continuous_attenAlong hG hR C q)
    (continuous_attenAlong hG hR (gaugePullback g C) q)
    hgu (fun s _ => g.inv_mul (x s)) (fun s _ => g.mul_inv (x s))
    (fun s _ => by
      simp only [attenAlong, atten, gaugePullback_A_apply, gaugePullback_Φ_apply, x, v]
      simp only [mul_add, add_mul, mul_assoc]
      abel)
  intro t ht
  have hx0 : x 0 = q.1 := by simp [x, metricFlow_zero]
  simpa only [naTransport, x, hx0] using hres t ht

/-- **Gauge invariance of boundary non-Abelian scattering data:**
if the gauge `g` is the identity at both endpoints `q.1` and `(metricFlow hG hR T q).1`,
then `C` and `gaugePullback g C` have identical scattering data along the geodesic. -/
theorem scatteringData_gaugeInvariant (g : NAGauge d R) (C : NAConnection d R)
    {q : Phase d} (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8))
    {T : ℝ} (hT : 0 ≤ T)
    (hin : ∀ s ∈ Icc 0 T, ‖(metricFlow hG hR s q).1‖ ≤ R₀)
    (hbd0 : g.u q.1 = 1) (hbdT : g.u (metricFlow hG hR T q).1 = 1) :
    naTransport hG hR (gaugePullback g C) q T = naTransport hG hR C q T := by
  have h := naTransport_gaugePullback hG hR g C hq ⟨le_rfl, hT⟩ hin T ⟨hT, le_rfl⟩
  have hinvT : g.uInv (metricFlow hG hR T q).1 = 1 := by
    have h1 := g.inv_mul (metricFlow hG hR T q).1
    rwa [hbdT, mul_one] at h1
  rw [h, hinvT, hbd0, one_mul, mul_one]

/-! ## Section 3: Exact non-Abelian pseudolinearization along geodesics -/

/-- The quotient `W(t) = U₁(t) * U₂(t)⁻¹` comparing parallel transport of `C₁` and `C₂`. -/
noncomputable def naQuotient (C₁ C₂ : NAConnection d R) (q : Phase d) (t : ℝ) : R :=
  naTransport hG hR C₁ q t * naTransportInv hG hR C₂ q t

/-- **Non-Abelian pseudolinearization (ODE form along general-metric geodesics):**
`W(t) = U₁(t) U₂(t)⁻¹` satisfies `W' + M₁ W - W M₂ = 0`. -/
theorem naQuotient_hasDerivAt (C₁ C₂ : NAConnection d R) (q : Phase d) (t : ℝ) :
    HasDerivAt (naQuotient hG hR C₁ C₂ q)
      (-atten G C₁ (metricFlow hG hR t q) * naQuotient hG hR C₁ C₂ q t +
        naQuotient hG hR C₁ C₂ q t * atten G C₂ (metricFlow hG hR t q)) t :=
  peanoBaker_quotient_hasDerivAt (continuous_attenAlong hG hR C₁ q)
    (continuous_attenAlong hG hR C₂ q) t

/-- **Non-Abelian pseudolinearization (Integral / Duhamel form along general-metric geodesics):**
equal scattering data (`U₁(T) = U₂(T)`) forces the matrix-weighted X-ray integral of
`(A₁ - A₂) + (Φ₁ - Φ₂)` to vanish. -/
theorem naQuotient_sub_one_eq_integral (C₁ C₂ : NAConnection d R) (q : Phase d) (T : ℝ) :
    naQuotient hG hR C₁ C₂ q T - 1 =
      -(∫ s in (0 : ℝ)..T,
        naTransport hG hR C₁ q T * naTransportInv hG hR C₁ q s *
          (atten G C₁ (metricFlow hG hR s q) - atten G C₂ (metricFlow hG hR s q)) *
          naTransport hG hR C₂ q s * naTransportInv hG hR C₂ q T) :=
  peanoBaker_quotient_sub_one_eq_integral (continuous_attenAlong hG hR C₁ q)
    (continuous_attenAlong hG hR C₂ q) T

theorem naWeightedIntegral_eq_zero_of_scattering_eq (C₁ C₂ : NAConnection d R) (q : Phase d)
    (T : ℝ) (hscat : naTransport hG hR C₁ q T = naTransport hG hR C₂ q T) :
    (∫ s in (0 : ℝ)..T,
      naTransport hG hR C₁ q T * naTransportInv hG hR C₁ q s *
        (atten G C₁ (metricFlow hG hR s q) - atten G C₂ (metricFlow hG hR s q)) *
        naTransport hG hR C₂ q s * naTransportInv hG hR C₂ q T) = 0 := by
  have hq1 : naQuotient hG hR C₁ C₂ q T = 1 := by
    rw [naQuotient, hscat, naTransport_mul_inv]
  have hint := naQuotient_sub_one_eq_integral hG hR C₁ C₂ q T
  rw [hq1, sub_self] at hint
  exact neg_eq_zero.mp hint.symm

end Transport

/-! ## Section 4: Affine-fibre locking & homogeneous propagation in all directions -/

section AffineLocking

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- **Affine-fibre locking on the unit `G(x)`-sphere (`d ≥ 2`):**
If an affine map `ξ ↦ L(ξ) + B` vanishes on a relative open neighborhood of `ξ₀` inside the
unit `G(x)`-sphere `{ξ | ⟪ξ, G x ξ⟫ = 1}`, then `L = 0` and `B = 0`.
This is the algebraic heart of the non-Abelian isolated-contact reduction: regularity on an open
cone of directions locks `(A₂, Φ₂) = u^*(A₁, Φ₁)` in **all** directions simultaneously. -/
theorem affine_vanish_on_open_metricSphere (hd : 2 ≤ d)
    {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) (x ξ₀ : Ed d)
    (hξ₀ : ⟪ξ₀, G x ξ₀⟫ = 1)
    {L : Ed d →L[ℝ] R} {B : R} {ε : ℝ} (hε : 0 < ε)
    (hvan : ∀ ξ : Ed d, ⟪ξ, G x ξ⟫ = 1 → ‖ξ - ξ₀‖ < ε → L ξ + B = 0) :
    L = 0 ∧ B = 0 := by
  have hGx_ne : G x ξ₀ ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hξ₀; norm_num at hξ₀
  -- Step 1: Every `w` `G(x)`-orthogonal to `ξ₀` satisfies `L w = 0`, and if `w ≠ 0`, `L ξ₀ = 0`.
  have horth : ∀ w : Ed d, ⟪w, G x ξ₀⟫ = 0 → w ≠ 0 → L w = 0 ∧ L ξ₀ = 0 := by
    intro w hw hwne
    have hpos : 0 < ⟪w, G x w⟫ := hG.pos x w hwne
    set N : ℝ := Real.sqrt ⟪w, G x w⟫
    have hN : 0 < N := Real.sqrt_pos.2 hpos
    set u : Ed d := N⁻¹ • w
    have hu_norm : ⟪u, G x u⟫ = 1 := by
      simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
      have hsq : N ^ 2 = ⟪w, G x w⟫ := Real.sq_sqrt hpos.le
      have hNne : N ≠ 0 := hN.ne'
      calc N⁻¹ * (N⁻¹ * ⟪w, G x w⟫) = (N⁻¹ * N⁻¹) * N ^ 2 := by rw [hsq]; ring
        _ = 1 := by field_simp [hNne]
    have hu_orth : ⟪u, G x ξ₀⟫ = 0 := by
      simp only [u, real_inner_smul_left, hw, mul_zero]
    have hu_orth' : ⟪ξ₀, G x u⟫ = 0 := by rw [← hG.symm, real_inner_comm]; exact hu_orth
    -- Great circle `γ(t) = cos t • ξ₀ + sin t • u` on the `G(x)`-unit sphere
    set γ : ℝ → Ed d := fun t => Real.cos t • ξ₀ + Real.sin t • u
    have hγ_sphere : ∀ t, ⟪γ t, G x (γ t)⟫ = 1 := fun t => by
      simp only [γ, map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hξ₀, hu_norm, hu_orth, hu_orth']
      nlinarith [Real.sin_sq_add_cos_sq t]
    have hγ0 : γ 0 = ξ₀ := by simp [γ]
    have hγcont : Continuous γ :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), L (γ t) + B = 0 := by
      have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t - ξ₀‖ < ε := by
        have htend : Tendsto (fun t => ‖γ t - ξ₀‖) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun t => ‖γ t - ξ₀‖) :=
            (hγcont.sub continuous_const).norm
          simpa [ContinuousAt, hγ0] using hc.continuousAt (x := 0)
        exact htend.eventually (gt_mem_nhds hε)
      exact hball.mono fun t ht => hvan (γ t) (hγ_sphere t) ht
    set f : ℝ → R := fun t => Real.cos t • L ξ₀ + Real.sin t • L u + B
    have hf_eq : ∀ t, L (γ t) + B = f t := fun t => by
      simp only [γ, f, map_add, map_smul]
    have hf_zero : f =ᶠ[𝓝 (0 : ℝ)] 0 := hnear.mono fun t ht => by
      rw [← hf_eq t]; exact ht
    have hf1 : ∀ t, HasDerivAt f (-Real.sin t • L ξ₀ + Real.cos t • L u) t := fun t => by
      have h1 := (Real.hasDerivAt_cos t).smul_const (L ξ₀)
      have h2 := (Real.hasDerivAt_sin t).smul_const (L u)
      have h3 := (h1.add h2).add_const B
      exact h3
    have hf2 : HasDerivAt (fun t => -Real.sin t • L ξ₀ + Real.cos t • L u)
        (-Real.cos 0 • L ξ₀ + (-Real.sin 0) • L u) 0 := by
      have h1 := ((Real.hasDerivAt_sin 0).neg).smul_const (L ξ₀)
      have h2 := (Real.hasDerivAt_cos 0).smul_const (L u)
      exact h1.add h2
    have hLu : L u = 0 := by
      have hd0 : deriv f 0 = 0 := by
        rw [hf_zero.deriv_eq]; simp
      have hd1 : deriv f 0 = L u := by
        simpa using (hf1 0).deriv
      exact hd1.symm.trans hd0
    have hLξ₀ : L ξ₀ = 0 := by
      have hderiv_zero : (fun t => -Real.sin t • L ξ₀ + Real.cos t • L u) =ᶠ[𝓝 (0 : ℝ)] 0 := by
        filter_upwards [hf_zero.eventually_nhds] with t ht
        have ht' : f =ᶠ[𝓝 t] 0 := ht
        have hd_t : deriv f t = 0 := by rw [ht'.deriv_eq]; simp
        exact (hf1 t).deriv.symm.trans hd_t
      have hd2_zero : deriv (fun t => -Real.sin t • L ξ₀ + Real.cos t • L u) 0 = 0 := by
        rw [hderiv_zero.deriv_eq]; simp
      have hd2_val : deriv (fun t => -Real.sin t • L ξ₀ + Real.cos t • L u) 0 = -L ξ₀ := by
        simpa using hf2.deriv
      exact neg_eq_zero.mp (hd2_val.symm.trans hd2_zero)
    have hLw : L w = 0 := by
      have hw_eq : w = N • u := by simp [u, smul_smul, hN.ne']
      rw [hw_eq, map_smul, hLu, smul_zero]
    exact ⟨hLw, hLξ₀⟩
  -- Step 2: Since `d ≥ 2`, there exists a nonzero vector `w₀` orthogonal to `G x ξ₀`.
  have hex_orth : ∃ w₀ : Ed d, ⟪w₀, G x ξ₀⟫ = 0 ∧ w₀ ≠ 0 := by
    let K : Submodule ℝ (Ed d) := (ℝ ∙ G x ξ₀)ᗮ
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ G x ξ₀)
      rw [show (ℝ ∙ G x ξ₀)ᗮ = K from rfl, hbot, finrank_bot, add_zero] at hsum
      have hspan : Module.finrank ℝ (ℝ ∙ G x ξ₀) ≤ 1 :=
        le_trans (finrank_span_le_card ({G x ξ₀} : Set (Ed d))) (by simp)
      have hdim : Module.finrank ℝ (Ed d) = d := by simp [Ed]
      omega
    obtain ⟨w₀, hw₀K, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
    refine ⟨w₀, ?_, hw₀ne⟩
    have hmem := (Submodule.mem_orthogonal (ℝ ∙ G x ξ₀) w₀).mp hw₀K (G x ξ₀)
      (Submodule.mem_span_singleton_self _)
    rwa [real_inner_comm] at hmem
  obtain ⟨w₀, hw₀_orth, hw₀_ne⟩ := hex_orth
  have hLξ₀ : L ξ₀ = 0 := (horth w₀ hw₀_orth hw₀_ne).2
  -- Step 3: Decompose any `v : Ed d` as `⟪v, G x ξ₀⟫ • ξ₀ + w` with `w ⊥ G x ξ₀`.
  have hL0 : L = 0 := by
    ext v
    set c : ℝ := ⟪v, G x ξ₀⟫
    set w : Ed d := v - c • ξ₀
    have hw_orth : ⟪w, G x ξ₀⟫ = 0 := by
      simp only [w, inner_sub_left, real_inner_smul_left, hξ₀, mul_one, c, sub_self]
    have hLw : L w = 0 := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (horth w hw_orth hw).1
    have hv : v = c • ξ₀ + w := by simp [w]
    rw [hv, map_add, map_smul, hLξ₀, hLw, smul_zero, add_zero]
    simp
  have hB0 : B = 0 := by
    have h := hvan ξ₀ hξ₀ (by simpa using hε)
    rw [hL0] at h
    simpa using h
  exact ⟨hL0, hB0⟩

/-- **Non-Abelian Regularity Locks Gauge in All Directions (`2 ≤ d`):**
If `W : Phase d → R` satisfies the matrix transport equation along unit-speed geodesics over an
open set `U ⊆ closedBall 0 R₀` and agrees with a fibre-independent differentiable `u : Ed d → R`
on `U ×ˢ {ξ | ⟪ξ, G x ξ⟫ = 1 ∧ ‖ξ - ξ₀‖ < ε}`, then at every `x ∈ U`:
1. `fderiv ℝ u x v + C₁.A x v * u x - u x * C₂.A x v = 0` for all `v : Ed d`, and
2. `C₁.Φ x * u x - u x * C₂.Φ x = 0`. -/
theorem naRegular_locks_gauge [CompleteSpace R] (hd : 2 ≤ d)
    {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀)
    (C₁ C₂ : NAConnection d R) {W : Phase d → R} {u : Ed d → R}
    {U : Set (Ed d)} (hUopen : IsOpen U) (hUball : U ⊆ closedBall (0 : Ed d) R₀)
    (hu : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (hW_ode : ∀ q : Phase d, q.1 ∈ U → metricHam G q = 1 / 2 →
      HasDerivAt (fun s => W (metricFlow hG hR s q))
        (-atten G C₁ q * W q + W q * atten G C₂ q) 0)
    {ξ₀ : Ed d} {ε : ℝ} (hε : 0 < ε)
    (hreg : ∀ x ∈ U, ∀ ξ : Ed d, ⟪ξ, G x ξ⟫ = 1 → ‖ξ - ξ₀‖ < ε → W (x, ξ) = u x) :
    ∀ x ∈ U, ⟪ξ₀, G x ξ₀⟫ = 1 →
      (∀ v : Ed d, fderiv ℝ u x v + C₁.A x v * u x - u x * C₂.A x v = 0) ∧
        C₁.Φ x * u x - u x * C₂.Φ x = 0 := by
  intro x hxU hξ₀
  -- Define the affine map `ξ ↦ L(ξ) + B` where `L(ξ) = du(G x ξ) + A₁(G x ξ) u - u A₂(G x ξ)`.
  let L_vel : Ed d →L[ℝ] R :=
    fderiv ℝ u x +
      ((ContinuousLinearMap.mul ℝ R).flip (u x)).comp (C₁.A x) -
      (ContinuousLinearMap.mul ℝ R (u x)).comp (C₂.A x)
  let L : Ed d →L[ℝ] R := L_vel.comp (G x)
  let B : R := C₁.Φ x * u x - u x * C₂.Φ x
  have hvan : ∀ ξ : Ed d, ⟪ξ, G x ξ⟫ = 1 → ‖ξ - ξ₀‖ < ε → L ξ + B = 0 := by
    intro ξ hξ hξnear
    have hqH : metricHam G (x, ξ) = 1 / 2 := by simp [metricHam, hξ]
    have hqBand : metricHam G (x, ξ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
      rw [hqH]; constructor <;> norm_num
    have hx_ball : ‖(metricFlow hG hR 0 (x, ξ)).1‖ ≤ R₀ := by
      simpa [metricFlow_zero, mem_closedBall, dist_zero_right] using hUball hxU
    have hflow_cont : Continuous (fun s => metricFlow hG hR s (x, ξ)) :=
      (metricFlow_contDiff hG hR 0).continuous.comp (continuous_const.prodMk continuous_id)
    have hnear_s : ∀ᶠ s in 𝓝 (0 : ℝ),
        W (metricFlow hG hR s (x, ξ)) = u (metricFlow hG hR s (x, ξ)).1 := by
      have hU_ev : ∀ᶠ s in 𝓝 (0 : ℝ), (metricFlow hG hR s (x, ξ)).1 ∈ U :=
        (continuous_fst.comp hflow_cont).continuousAt.eventually
          (by simpa [metricFlow_zero] using hUopen.mem_nhds hxU)
      have hξ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖(metricFlow hG hR s (x, ξ)).2 - ξ₀‖ < ε := by
        have hc : Continuous (fun s => ‖(metricFlow hG hR s (x, ξ)).2 - ξ₀‖) :=
          ((continuous_snd.comp hflow_cont).sub continuous_const).norm
        have hlt0 : ‖(metricFlow hG hR 0 (x, ξ)).2 - ξ₀‖ < ε := by
          simpa [metricFlow_zero] using hξnear
        exact (hc.continuousAt (x := 0)).eventually (gt_mem_nhds hlt0)
      filter_upwards [hU_ev, hξ_ev] with s hsU hsξ
      have hHs : ⟪(metricFlow hG hR s (x, ξ)).2,
          G (metricFlow hG hR s (x, ξ)).1 (metricFlow hG hR s (x, ξ)).2⟫ = 1 := by
        have hm := metricFlow_ham hG hR (x, ξ) s
        rw [hqH] at hm
        unfold metricHam at hm
        linarith
      exact hreg _ hsU _ hHs hsξ
    have hd_W := hW_ode (x, ξ) hxU hqH
    have hd_u : HasDerivAt (fun s => u (metricFlow hG hR s (x, ξ)).1)
        (fderiv ℝ u x (G x ξ)) 0 := by
      have hv := metricFlow_velocity hG hR hqBand hx_ball
      have hfu : HasFDerivAt u (fderiv ℝ u x) (metricFlow hG hR 0 (x, ξ)).1 := by
        rw [metricFlow_zero]; exact (hu x hxU).hasFDerivAt
      have hdu : HasDerivAt (fun s => u (metricFlow hG hR s (x, ξ)).1)
          (fderiv ℝ u x (G (metricFlow hG hR 0 (x, ξ)).1 (metricFlow hG hR 0 (x, ξ)).2)) 0 :=
        hfu.comp_hasDerivAt (0 : ℝ) hv
      rw [metricFlow_zero] at hdu
      exact hdu
    have hd_eq : fderiv ℝ u x (G x ξ) =
        -atten G C₁ (x, ξ) * W (x, ξ) + W (x, ξ) * atten G C₂ (x, ξ) :=
      hd_u.unique (hd_W.congr_of_eventuallyEq (hnear_s.mono fun _ h => h.symm))
    have hW_eq : W (x, ξ) = u x := hreg x hxU ξ hξ hξnear
    rw [hW_eq] at hd_eq
    simp only [L, L_vel, B, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [hd_eq]
    simp only [atten, neg_add, add_mul, mul_add, neg_mul]
    abel
  obtain ⟨hL0, hB0⟩ := affine_vanish_on_open_metricSphere hd hG x ξ₀ hξ₀ hε hvan
  refine ⟨fun v => ?_, hB0⟩
  -- Since `G x` is symmetric positive definite on finite-dimensional `Ed d`, `G x` is surjective.
  have hGinj : Function.Injective (G x) := by
    intro a b hab
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hG.pos x (a - b) hsub
    have h0 : G x (a - b) = 0 := by rw [map_sub, hab, sub_self]
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hGsurj : Function.Surjective (G x) :=
    LinearMap.surjective_of_injective (f := (G x).toLinearMap) hGinj
  obtain ⟨ξ, hGξ⟩ := hGsurj v
  have h0 := congrArg (fun f : Ed d →L[ℝ] R => f ξ) hL0
  simpa only [L, L_vel, ContinuousLinearMap.comp_apply, zero_apply, sub_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', hGξ] using h0

/-- **Homogeneous propagation along any geodesic over a locked open set:**
Once `u` satisfies the locked gauge equations on `U`, for **every** unit-speed geodesic segment
`γ([a, b]) ⊆ U` (in ANY direction, not just the open cone `A`), any transport solution `W`
agreeing with `u` at a single time `t₀ ∈ [a, b]` agrees with `u` along the entire segment `[a, b]`.
This is the exact transport step powering the non-Abelian exterior-ball isolated-contact proof. -/
theorem naRegular_propagate_along_geodesic [CompleteSpace R]
    {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀)
    (C₁ C₂ : NAConnection d R) {W : Phase d → R} {u : Ed d → R}
    {U : Set (Ed d)} (hUball : U ⊆ closedBall (0 : Ed d) R₀)
    (hu : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (hlockA : ∀ x ∈ U, ∀ v : Ed d, fderiv ℝ u x v + C₁.A x v * u x - u x * C₂.A x v = 0)
    (hlockΦ : ∀ x ∈ U, C₁.Φ x * u x - u x * C₂.Φ x = 0)
    {q : Phase d} (hq : metricHam G q = 1 / 2)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγU : ∀ s ∈ Icc a b, (metricFlow hG hR s q).1 ∈ U)
    (hW_ode : ∀ s ∈ Icc a b,
      HasDerivAt (fun r => W (metricFlow hG hR r q))
        (-atten G C₁ (metricFlow hG hR s q) * W (metricFlow hG hR s q) +
          W (metricFlow hG hR s q) * atten G C₂ (metricFlow hG hR s q)) s)
    (hmatch : W (metricFlow hG hR t₀ q) = u (metricFlow hG hR t₀ q).1) :
    ∀ t ∈ Icc a b, W (metricFlow hG hR t q) = u (metricFlow hG hR t q).1 := by
  have hqBand : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hq]; constructor <;> norm_num
  set Z : ℝ → R := fun s => W (metricFlow hG hR s q) - u (metricFlow hG hR s q).1
  have hZd : ∀ s ∈ Icc a b, HasDerivAt Z
      (-attenAlong hG hR C₁ q s * Z s + Z s * attenAlong hG hR C₂ q s) s := fun s hs => by
    have hxU : (metricFlow hG hR s q).1 ∈ U := hγU s hs
    have hxBall : ‖(metricFlow hG hR s q).1‖ ≤ R₀ := by
      simpa [mem_closedBall, dist_zero_right] using hUball hxU
    have hvel := metricFlow_velocity hG hR hqBand hxBall
    have hdu := (hu _ hxU).hasFDerivAt.comp_hasDerivAt s hvel
    have hdiff := (hW_ode s hs).sub hdu
    refine hdiff.congr_deriv ?_
    set x := (metricFlow hG hR s q).1
    set v := G x (metricFlow hG hR s q).2
    have hA0 := hlockA x hxU v
    have hΦ0 := hlockΦ x hxU
    have hu_eq : fderiv ℝ u x v = -atten G C₁ (metricFlow hG hR s q) * u x +
        u x * atten G C₂ (metricFlow hG hR s q) := by
      have hsub : fderiv ℝ u x v - (-atten G C₁ (metricFlow hG hR s q) * u x +
          u x * atten G C₂ (metricFlow hG hR s q)) = 0 := by
        simp only [atten, neg_add, add_mul, mul_add, neg_mul]
        calc fderiv ℝ u x v -
              (-(C₁.A x v * u x) + -(C₁.Φ x * u x) + (u x * C₂.A x v + u x * C₂.Φ x))
            = (fderiv ℝ u x v + C₁.A x v * u x - u x * C₂.A x v) +
                (C₁.Φ x * u x - u x * C₂.Φ x) := by abel
          _ = 0 + 0 := by rw [hA0, hΦ0]
          _ = 0 := add_zero 0
      exact sub_eq_zero.mp hsub
    simp only [Z, attenAlong, x] at hu_eq ⊢
    rw [hu_eq]
    simp only [mul_sub, sub_mul, neg_mul]
    abel
  have hZcont : ContinuousOn Z (Icc a b) := fun s hs => (hZd s hs).continuousAt.continuousWithinAt
  have hZ0 : Z t₀ = 0 := sub_eq_zero.mpr hmatch
  intro t ht
  exact sub_eq_zero.mp (twoSidedLinearODE_eq_zero ht₀
    (continuous_attenAlong hG hR C₁ q).neg.continuousOn
    (continuous_attenAlong hG hR C₂ q).continuousOn
    hZcont hZd hZ0 t ht)

end AffineLocking

/-! ## Section 5: Normal gauge construction & infinite-order boundary jet determination -/

section BoundaryJets

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

section NormalGauge

variable [CompleteSpace R]

/-- **Normal-gauge propagator** solving `∂_n g + A(·, e₀) g = 0` along normal lines `y + r • e₀`
with `g = 1` on the hyperplane `{⟪x, e₀⟫ = 0}`. -/
noncomputable def normalGauge (C : NAConnection d R) (e₀ : Ed d) (x : Ed d) : R :=
  peanoBaker (fun r => C.A (x - ⟪x, e₀⟫ • e₀ + r • e₀) e₀) ⟪x, e₀⟫

/-- Inverse of `normalGauge`. -/
noncomputable def normalGaugeInv (C : NAConnection d R) (e₀ : Ed d) (x : Ed d) : R :=
  peanoBakerInv (fun r => C.A (x - ⟪x, e₀⟫ • e₀ + r • e₀) e₀) ⟪x, e₀⟫

omit [CompleteSpace R] in
theorem normalGauge_on_hyperplane (C : NAConnection d R) (e₀ x : Ed d) (hx : ⟪x, e₀⟫ = 0) :
    normalGauge C e₀ x = 1 := by
  simp [normalGauge, hx]

theorem normalGauge_mul_inv (C : NAConnection d R) (e₀ x : Ed d) :
    normalGauge C e₀ x * normalGaugeInv C e₀ x = 1 := by
  refine peanoBaker_mul_peanoBakerInv ?_ _
  exact (C.smoothA.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

theorem normalGaugeInv_mul (C : NAConnection d R) (e₀ x : Ed d) :
    normalGaugeInv C e₀ x * normalGauge C e₀ x = 1 := by
  refine peanoBakerInv_mul_peanoBaker ?_ _
  exact (C.smoothA.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

/-- Along every normal ray `r ↦ y + r • e₀` (`⟪y, e₀⟫ = 0`, `‖e₀‖ = 1`), `normalGauge` kills
the normal component of `C.A`: `g⁻¹ ∂_r g + g⁻¹ A(e₀) g = 0`. -/
theorem normalGauge_kills_normal_component (C : NAConnection d R) {e₀ y : Ed d}
    (he₀ : ‖e₀‖ = 1) (hy : ⟪y, e₀⟫ = 0) (r : ℝ) :
    HasDerivAt (fun s => normalGauge C e₀ (y + s • e₀))
      (-C.A (y + r • e₀) e₀ * normalGauge C e₀ (y + r • e₀)) r ∧
      normalGaugeInv C e₀ (y + r • e₀) * (-C.A (y + r • e₀) e₀ * normalGauge C e₀ (y + r • e₀)) +
        normalGaugeInv C e₀ (y + r • e₀) * C.A (y + r • e₀) e₀ *
          normalGauge C e₀ (y + r • e₀) = 0 := by
  have hinner : ∀ s : ℝ, ⟪y + s • e₀, e₀⟫ = s := fun s => by
    rw [inner_add_left, real_inner_smul_left, hy, zero_add, real_inner_self_eq_norm_sq, he₀]
    ring
  have hbase : ∀ s : ℝ, y + s • e₀ - ⟪y + s • e₀, e₀⟫ • e₀ = y := fun s => by
    rw [hinner s]; abel
  have hfun : (fun s => normalGauge C e₀ (y + s • e₀)) =
      peanoBaker (fun t => C.A (y + t • e₀) e₀) := by
    funext s
    unfold normalGauge
    rw [hbase s, hinner s]
  have hcont : Continuous (fun t : ℝ => C.A (y + t • e₀) e₀) := by
    have hline : Continuous (fun t : ℝ => y + t • e₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (C.smoothA.continuous.comp hline).clm_apply continuous_const
  have hd : HasDerivAt (fun s => normalGauge C e₀ (y + s • e₀))
      (-C.A (y + r • e₀) e₀ * normalGauge C e₀ (y + r • e₀)) r := by
    have h1 := peanoBaker_hasDerivAt hcont r
    have hval : peanoBaker (fun t => C.A (y + t • e₀) e₀) r = normalGauge C e₀ (y + r • e₀) :=
      (congrFun hfun r).symm
    rw [hval] at h1
    rwa [hfun]
  refine ⟨hd, ?_⟩
  simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]

end NormalGauge

/-- **Algebraic boundary-jet separation at order `k` (`d ≥ 2`):**
If `e₀` is a unit normal, `G₀` is symmetric positive definite with `G₀ e₀ = e₀`,
`A_k : Ed d →L[ℝ] R` has zero normal component `A_k e₀ = 0`, `Φ_k : R`, and a continuous function
`w_next : Ed d → R` satisfies
`⟪ξ, e₀⟫ • w_next ξ + A_k (G₀ ξ) + Φ_k = 0`
for all `ξ` on the unit `G₀`-sphere `{ξ | ⟪ξ, G₀ ξ⟫ = 1}`, then
**`A_k = 0`, `Φ_k = 0`, AND `w_next ξ = 0` for all `ξ` on the unit `G₀`-sphere!**
(Note: `2 ≤ d` is sharp; in `d = 1`, `e₀^⊥ = 0` allows `w_next (±e₀) = ∓Φ_k`.) -/
theorem boundaryJet_algebraic_step (hd : 2 ≤ d)
    {G₀ : Ed d →L[ℝ] Ed d}
    (hGsymm : ∀ u w, ⟪G₀ u, w⟫ = ⟪u, G₀ w⟫)
    (hGpos : ∀ u, u ≠ 0 → 0 < ⟪u, G₀ u⟫)
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1) (hGe₀ : G₀ e₀ = e₀)
    {A_k : Ed d →L[ℝ] R} (hAnorm : A_k e₀ = 0) (Φ_k : R)
    {w_next : Ed d → R} (hw_cont : Continuous w_next)
    (hjet : ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → ⟪ξ, e₀⟫ • w_next ξ + A_k (G₀ ξ) + Φ_k = 0) :
    (∀ v : Ed d, A_k v = 0) ∧ Φ_k = 0 ∧ (∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_next ξ = 0) := by
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  -- Step 1: On tangential unit vectors `ξ ⊥ e₀`, `⟪ξ, e₀⟫ = 0`, so `A_k (G₀ ξ) + Φ_k = 0`
  -- for both `+ξ` and `-ξ`. Adding/subtracting kills both `Φ_k` and `A_k (G₀ ξ)`.
  have htan : ∀ ξ : Ed d, ⟪ξ, e₀⟫ = 0 → ⟪ξ, G₀ ξ⟫ = 1 → A_k (G₀ ξ) = 0 ∧ Φ_k = 0 := by
    intro ξ hξ0 hξ1
    have hplus := hjet ξ hξ1
    have hminus := hjet (-ξ) (by simp [hξ1])
    rw [hξ0, zero_smul, zero_add] at hplus
    rw [inner_neg_left, hξ0, neg_zero, zero_smul, zero_add, map_neg, map_neg] at hminus
    have h2Φ : (2 : ℝ) • Φ_k = 0 := by
      rw [two_smul]
      calc Φ_k + Φ_k = (A_k (G₀ ξ) + Φ_k) + (-A_k (G₀ ξ) + Φ_k) := by abel
        _ = 0 + 0 := by rw [hplus, hminus]
        _ = 0 := add_zero 0
    have hΦ : Φ_k = 0 := by
      have hinv := congrArg ((2⁻¹ : ℝ) • ·) h2Φ
      simpa [smul_smul] using hinv
    rw [hΦ, add_zero] at hplus
    exact ⟨hplus, hΦ⟩
  -- Step 2: `A_k (G₀ ξ) = 0` for all `ξ`, hence `A_k = 0` since `G₀` is surjective.
  have hA_on_tan : ∀ ξ : Ed d, ⟪ξ, e₀⟫ = 0 → A_k (G₀ ξ) = 0 := by
    intro ξ hξ0
    by_cases hξ : ξ = 0
    · simp [hξ]
    · have hpos : 0 < ⟪ξ, G₀ ξ⟫ := hGpos ξ hξ
      set N : ℝ := Real.sqrt ⟪ξ, G₀ ξ⟫
      have hN : 0 < N := Real.sqrt_pos.2 hpos
      have hunit : ⟪N⁻¹ • ξ, G₀ (N⁻¹ • ξ)⟫ = 1 := by
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
        have hsq : N ^ 2 = ⟪ξ, G₀ ξ⟫ := Real.sq_sqrt hpos.le
        have hNne : N ≠ 0 := hN.ne'
        calc N⁻¹ * (N⁻¹ * ⟪ξ, G₀ ξ⟫) = (N⁻¹ * N⁻¹) * N ^ 2 := by rw [hsq]; ring
          _ = 1 := by field_simp [hNne]
      have h0 : ⟪N⁻¹ • ξ, e₀⟫ = 0 := by simp [real_inner_smul_left, hξ0]
      have hAunit := (htan (N⁻¹ • ξ) h0 hunit).1
      have hξeq : ξ = N • (N⁻¹ • ξ) := by simp [smul_smul, hN.ne']
      rw [hξeq, map_smul, map_smul, hAunit, smul_zero]
  have hA_G_all : ∀ ξ : Ed d, A_k (G₀ ξ) = 0 := by
    intro ξ
    set c : ℝ := ⟪ξ, e₀⟫
    set η : Ed d := ξ - c • e₀
    have hη0 : ⟪η, e₀⟫ = 0 := by
      simp only [η, inner_sub_left, real_inner_smul_left, he₀_sq, mul_one, c, sub_self]
    have hξeq : ξ = c • e₀ + η := by simp [η]
    rw [hξeq, map_add, map_smul, hGe₀, map_add, map_smul, hAnorm, hA_on_tan η hη0,
      smul_zero, add_zero]
  have hGinj : Function.Injective G₀ := by
    intro a b hab
    by_contra hne
    have hpos := hGpos (a - b) (sub_ne_zero.mpr hne)
    have h0 : G₀ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hGsurj : Function.Surjective G₀ :=
    LinearMap.surjective_of_injective (f := G₀.toLinearMap) hGinj
  have hA0 : ∀ v : Ed d, A_k v = 0 := fun v => by
    obtain ⟨ξ, hξ⟩ := hGsurj v
    rw [← hξ]; exact hA_G_all ξ
  -- Step 3: Since `2 ≤ d`, `e₀^⊥` contains a nonzero vector `η₀`, giving `Φ_k = 0`.
  have hΦ0 : Φ_k = 0 := by
    let K : Submodule ℝ (Ed d) := (ℝ ∙ e₀)ᗮ
    have hK_ne_bot : K ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
      rw [show (ℝ ∙ e₀)ᗮ = K from rfl, hbot, finrank_bot, add_zero] at hsum
      have hspan : Module.finrank ℝ (ℝ ∙ e₀) ≤ 1 :=
        le_trans (finrank_span_le_card ({e₀} : Set (Ed d))) (by simp)
      have hdim : Module.finrank ℝ (Ed d) = d := by simp [Ed]
      omega
    obtain ⟨η₀, hη₀K, hη₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
    have hη₀0 : ⟪η₀, e₀⟫ = 0 := by
      have hmem := (Submodule.mem_orthogonal (ℝ ∙ e₀) η₀).mp hη₀K e₀
        (Submodule.mem_span_singleton_self _)
      rwa [real_inner_comm] at hmem
    have hpos : 0 < ⟪η₀, G₀ η₀⟫ := hGpos η₀ hη₀ne
    set N : ℝ := Real.sqrt ⟪η₀, G₀ η₀⟫
    have hN : 0 < N := Real.sqrt_pos.2 hpos
    have hunit : ⟪N⁻¹ • η₀, G₀ (N⁻¹ • η₀)⟫ = 1 := by
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hsq : N ^ 2 = ⟪η₀, G₀ η₀⟫ := Real.sq_sqrt hpos.le
      have hNne : N ≠ 0 := hN.ne'
      calc N⁻¹ * (N⁻¹ * ⟪η₀, G₀ η₀⟫) = (N⁻¹ * N⁻¹) * N ^ 2 := by rw [hsq]; ring
        _ = 1 := by field_simp [hNne]
    exact (htan (N⁻¹ • η₀) (by simp [real_inner_smul_left, hη₀0]) hunit).2
  -- Step 4: `w_next ξ = 0` for all `ξ` on the unit `G₀`-sphere (first when `⟪ξ, e₀⟫ ≠ 0`,
  -- then on the equator `⟪ξ, e₀⟫ = 0` by continuity along the great circle toward `e₀`).
  have hw_nz : ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → ⟪ξ, e₀⟫ ≠ 0 → w_next ξ = 0 := by
    intro ξ hξ1 hne
    have h := hjet ξ hξ1
    rw [hA_G_all ξ, hΦ0, add_zero, add_zero] at h
    have hinv := congrArg (⟪ξ, e₀⟫⁻¹ • ·) h
    simpa [smul_smul, hne] using hinv
  have hw_all : ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_next ξ = 0 := by
    intro ξ hξ1
    by_cases h0 : ⟪ξ, e₀⟫ = 0
    · set γ : ℝ → Ed d := fun t => Real.cos t • ξ + Real.sin t • e₀
      have hξ_Ge₀ : ⟪ξ, G₀ e₀⟫ = 0 := by rw [hGe₀]; exact h0
      have he₀_Gξ : ⟪e₀, G₀ ξ⟫ = 0 := by rw [← hGsymm, hGe₀, real_inner_comm]; exact h0
      have he₀_Ge₀ : ⟪e₀, G₀ e₀⟫ = 1 := by rw [hGe₀]; exact he₀_sq
      have hγ_sphere : ∀ t, ⟪γ t, G₀ (γ t)⟫ = 1 := fun t => by
        simp only [γ, map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hξ1, hξ_Ge₀, he₀_Gξ, he₀_Ge₀]
        nlinarith [Real.sin_sq_add_cos_sq t]
      have hγ_inner : ∀ t, ⟪γ t, e₀⟫ = Real.sin t := fun t => by
        simp only [γ, inner_add_left, real_inner_smul_left, h0, he₀_sq, mul_zero, mul_one, zero_add]
      set seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      have hseq_zero : ∀ n : ℕ, w_next (γ (seq n)) = 0 := fun n => by
        have ht_pos : 0 < seq n := by positivity
        have ht_le : seq n ≤ 1 := by
          dsimp [seq]
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsin_pos : 0 < Real.sin (seq n) :=
          Real.sin_pos_of_pos_of_lt_pi ht_pos
            (lt_of_le_of_lt ht_le (by linarith [Real.pi_gt_three]))
        exact hw_nz (γ (seq n)) (hγ_sphere (seq n)) (by rw [hγ_inner]; exact hsin_pos.ne')
      have hγ_cont : Continuous γ :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      have htend_seq : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htend_val : Tendsto (fun n => w_next (γ (seq n))) atTop (𝓝 (w_next (γ 0))) :=
        ((hw_cont.comp hγ_cont).continuousAt (x := 0)).tendsto.comp htend_seq
      have htend_zero : Tendsto (fun n => w_next (γ (seq n))) atTop (𝓝 (0 : R)) := by
        simp [hseq_zero]
      have hγ0 : γ 0 = ξ := by simp [γ]
      rw [hγ0] at htend_val
      exact tendsto_nhds_unique htend_val htend_zero
    · exact hw_nz ξ hξ1 h0
  exact ⟨hA0, hΦ0, hw_all⟩

/-- **Infinite-order boundary-jet determination (recursive form, `d ≥ 2`):**
Given normal-gauge Taylor jets `A_jet k`, `Φ_jet k`, and transport-residual jets `w_jet k`
satisfying `w_jet 0 = 0` on the unit `G₀`-sphere and the order-`k` transport jet equation whenever
all lower jets vanish, ALL orders `k : ℕ` vanish identically. -/
theorem naBoundaryJets_eq_all_orders (hd : 2 ≤ d)
    {G₀ : Ed d →L[ℝ] Ed d}
    (hGsymm : ∀ u w, ⟪G₀ u, w⟫ = ⟪u, G₀ w⟫)
    (hGpos : ∀ u, u ≠ 0 → 0 < ⟪u, G₀ u⟫)
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1) (hGe₀ : G₀ e₀ = e₀)
    (A_jet : ℕ → Ed d →L[ℝ] R) (Φ_jet : ℕ → R) (w_jet : ℕ → Ed d → R)
    (hAnorm : ∀ k, A_jet k e₀ = 0)
    (hw_cont : ∀ k, Continuous (w_jet k))
    (hw0 : ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_jet 0 ξ = 0)
    (hrec : ∀ k : ℕ,
      (∀ j < k, (∀ v, A_jet j v = 0) ∧ Φ_jet j = 0) →
      (∀ j ≤ k, ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_jet j ξ = 0) →
      ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 →
        ⟪ξ, e₀⟫ • w_jet (k + 1) ξ + A_jet k (G₀ ξ) + Φ_jet k = 0) :
    ∀ k : ℕ, (∀ v : Ed d, A_jet k v = 0) ∧ Φ_jet k = 0 ∧
      (∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_jet k ξ = 0) := by
  have hmain : ∀ k : ℕ, (∀ v : Ed d, A_jet k v = 0) ∧ Φ_jet k = 0 ∧
      (∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_jet (k + 1) ξ = 0) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hAF : ∀ j < k, (∀ v, A_jet j v = 0) ∧ Φ_jet j = 0 := fun j hj =>
        ⟨(ih j hj).1, (ih j hj).2.1⟩
      have hwle : ∀ j ≤ k, ∀ ξ : Ed d, ⟪ξ, G₀ ξ⟫ = 1 → w_jet j ξ = 0 := by
        intro j hj ξ hξ
        cases j with
        | zero => exact hw0 ξ hξ
        | succ m => exact (ih m (Nat.lt_of_succ_le hj)).2.2 ξ hξ
      exact boundaryJet_algebraic_step hd hGsymm hGpos he₀ hGe₀ (hAnorm k) (Φ_jet k)
        (hw_cont (k + 1)) (hrec k hAF hwle)
  intro k
  refine ⟨(hmain k).1, (hmain k).2.1, ?_⟩
  cases k with
  | zero => exact hw0
  | succ m => exact (hmain m).2.2

section FlatPDEJets

private lemma contDiff_deriv_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have heq : deriv f = fun r => fderiv ℝ f r 1 := by
    funext r
    exact ((hf.differentiable (by simp) r).hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma iteratedDeriv_mul_eq_zero_of_right
    {g h : ℝ → R} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ k : ℕ, (∀ j ≤ k, iteratedDeriv j h 0 = 0) →
      iteratedDeriv k (fun r : ℝ => g r * h r) 0 = 0 := by
  intro k
  induction k generalizing g h with
  | zero =>
    intro h0
    have h00 := h0 0 le_rfl
    simp only [iteratedDeriv_zero] at h00 ⊢
    rw [h00, mul_zero]
  | succ k ih =>
    intro h0
    rw [iteratedDeriv_succ']
    have hder : deriv (fun r : ℝ => g r * h r) =
        (fun r : ℝ => deriv g r * h r) + (fun r : ℝ => g r * deriv h r) := by
      funext r
      exact ((hg.differentiable (by simp) r).hasDerivAt.mul
        (hh.differentiable (by simp) r).hasDerivAt).deriv
    rw [hder]
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_deriv_real hg
    have hh' : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := contDiff_deriv_real hh
    rw [iteratedDeriv_add ((hg'.mul hh).contDiffAt.of_le (by simp))
      ((hg.mul hh').contDiffAt.of_le (by simp))]
    have h1 : iteratedDeriv k (fun r : ℝ => deriv g r * h r) 0 = 0 :=
      ih hg' hh (fun j hj => h0 j (Nat.le_succ_of_le hj))
    have h2 : iteratedDeriv k (fun r : ℝ => g r * deriv h r) 0 = 0 :=
      ih hg hh' (fun j hj => by
        rw [← iteratedDeriv_succ']
        exact h0 (j + 1) (Nat.succ_le_succ hj))
    rw [h1, h2, add_zero]

private lemma iteratedDeriv_mul_eq_zero_of_left
    {g h : ℝ → R} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ k : ℕ, (∀ j ≤ k, iteratedDeriv j g 0 = 0) →
      iteratedDeriv k (fun r : ℝ => g r * h r) 0 = 0 := by
  intro k
  induction k generalizing g h with
  | zero =>
    intro h0
    have h00 := h0 0 le_rfl
    simp only [iteratedDeriv_zero] at h00 ⊢
    rw [h00, zero_mul]
  | succ k ih =>
    intro h0
    rw [iteratedDeriv_succ']
    have hder : deriv (fun r : ℝ => g r * h r) =
        (fun r : ℝ => deriv g r * h r) + (fun r : ℝ => g r * deriv h r) := by
      funext r
      exact ((hg.differentiable (by simp) r).hasDerivAt.mul
        (hh.differentiable (by simp) r).hasDerivAt).deriv
    rw [hder]
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := contDiff_deriv_real hg
    have hh' : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := contDiff_deriv_real hh
    rw [iteratedDeriv_add ((hg'.mul hh).contDiffAt.of_le (by simp))
      ((hg.mul hh').contDiffAt.of_le (by simp))]
    have h1 : iteratedDeriv k (fun r : ℝ => deriv g r * h r) 0 = 0 :=
      ih hg' hh (fun j hj => by
        rw [← iteratedDeriv_succ']
        exact h0 (j + 1) (Nat.succ_le_succ hj))
    have h2 : iteratedDeriv k (fun r : ℝ => g r * deriv h r) 0 = 0 :=
      ih hg hh' (fun j hj => h0 j (Nat.le_succ_of_le hj))
    rw [h1, h2, add_zero]

private lemma iteratedDeriv_clm_apply_val
    {F : ℝ → Ed d →L[ℝ] R} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : Ed d) :
    ∀ k : ℕ, iteratedDeriv k (fun r : ℝ => F r v) 0 = (iteratedDeriv k F 0) v := by
  intro k
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hder : deriv (fun r : ℝ => F r v) = fun r : ℝ => (deriv F r) v := by
      funext r
      have h1 := ((ContinuousLinearMap.apply ℝ R v).hasFDerivAt.comp_hasDerivAt r
        (hF.differentiable (by simp) r).hasDerivAt).deriv
      exact h1
    rw [hder]
    exact ih (contDiff_deriv_real hF)

private noncomputable def dirDeriv (v : Ed d) (f : Ed d → R) (x : Ed d) : R :=
  fderiv ℝ f x v

private lemma contDiff_dirDeriv (v : Ed d) {f : Ed d → R} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (dirDeriv v f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma contDiff_iterate_dirDeriv (v : Ed d) :
    ∀ k : ℕ, ∀ {f : Ed d → R}, ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) ((dirDeriv v)^[k] f) := by
  intro k
  induction k with
  | zero => intro f hf; exact hf
  | succ k ih =>
    intro f hf
    rw [Function.iterate_succ']
    exact contDiff_dirDeriv v (ih hf)

private lemma dirDeriv_comm (v w : Ed d) {f : Ed d → R} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : Ed d) :
    dirDeriv v (dirDeriv w f) x = dirDeriv w (dirDeriv v f) x := by
  have h1 : dirDeriv v (dirDeriv w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
    have hd := (ContinuousLinearMap.apply ℝ R w).hasFDerivAt.comp x
      ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L => L v) hd.fderiv
  have h2 : dirDeriv w (dirDeriv v f) x = fderiv ℝ (fderiv ℝ f) x w v := by
    have hd := (ContinuousLinearMap.apply ℝ R v).hasFDerivAt.comp x
      ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L => L w) hd.fderiv
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w

private lemma iterate_dirDeriv_comm (e₀ v : Ed d) :
    ∀ k : ℕ, ∀ {f : Ed d → R}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x : Ed d,
      (dirDeriv e₀)^[k] (dirDeriv v f) x = dirDeriv v ((dirDeriv e₀)^[k] f) x := by
  intro k
  induction k with
  | zero => intro f _ x; rfl
  | succ k ih =>
    intro f hf x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hcomm : dirDeriv e₀ (dirDeriv v f) = dirDeriv v (dirDeriv e₀ f) :=
      funext (dirDeriv_comm e₀ v hf)
    rw [hcomm]
    exact ih (contDiff_dirDeriv e₀ hf) x

private lemma iteratedDeriv_line_eq_iterate_dirDeriv (e₀ : Ed d) :
    ∀ k : ℕ, ∀ {f : Ed d → R}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x : Ed d,
      iteratedDeriv k (fun r : ℝ => f (x + r • e₀)) 0 = (dirDeriv e₀)^[k] f x := by
  intro k
  induction k with
  | zero => intro f _ x; simp
  | succ k ih =>
    intro f hf x
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hder : deriv (fun r : ℝ => f (x + r • e₀)) = fun r : ℝ => dirDeriv e₀ f (x + r • e₀) := by
      funext r
      have hline : HasDerivAt (fun s : ℝ => x + s • e₀) e₀ r := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const e₀).const_add x
      exact ((hf.differentiable (by simp) (x + r • e₀)).hasFDerivAt.comp_hasDerivAt r hline).deriv
    rw [hder]
    exact ih (contDiff_dirDeriv e₀ hf) x

private lemma contDiff_iterate_dirDeriv_pair (e₀ : Ed d) :
    ∀ k : ℕ, ∀ {F : Phase d → R}, ContDiff ℝ (⊤ : ℕ∞) F →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase d => (dirDeriv e₀)^[k] (fun z => F (z, p.2)) p.1) := by
  intro k
  induction k with
  | zero => intro F hF; simpa using hF
  | succ k ih =>
    intro F hF
    have hstep : (fun p : Phase d => dirDeriv e₀ (fun z => F (z, p.2)) p.1) =
        fun p : Phase d => fderiv ℝ F p (e₀, (0 : Ed d)) := by
      funext ⟨x, ξ⟩
      have hinj : HasFDerivAt (fun z : Ed d => (z, ξ))
          ((ContinuousLinearMap.id ℝ (Ed d)).prod (0 : Ed d →L[ℝ] Ed d)) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x)
      have hcomp := ((hF.differentiable (by simp) (x, ξ)).hasFDerivAt.comp x hinj).fderiv
      exact congrArg (fun L => L e₀) hcomp
    have hstep_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Phase d => dirDeriv e₀ (fun z => F (z, p.2)) p.1) := by
      rw [hstep]
      exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    have hrewrite : (fun p : Phase d => (dirDeriv e₀)^[k + 1] (fun z => F (z, p.2)) p.1) =
        fun p : Phase d =>
          (dirDeriv e₀)^[k] (fun z => dirDeriv e₀ (fun z' => F (z', p.2)) z) p.1 := by
      funext p
      rw [Function.iterate_succ_apply]
    rw [hrewrite]
    exact ih hstep_smooth

/-- **Concrete `C^∞` infinite-order boundary jet determination from the matrix transport PDE:**
Let `C₁, C₂` be smooth connections + Higgs fields in normal gauge (`Cᵢ.A x e₀ = 0` everywhere)
along a unit normal `e₀`, and let `W : Ed d → Ed d → R` be a smooth solution of the Euclidean
non-Abelian transport PDE
`D_x W(x, ξ) ξ + (C₁.A x ξ + C₁.Φ x) W(x, ξ) - W(x, ξ) (C₂.A x ξ + C₂.Φ x) = 0`
satisfying `W(y, ξ) = 1` on the boundary hyperplane `{⟪y, e₀⟫ = 0}` for all unit directions `ξ`.
Then EVERY normal derivative of `C₁.A - C₂.A`, `C₁.Φ - C₂.Φ`, and `W - 1` vanishes identically
on the boundary hyperplane `{⟪y, e₀⟫ = 0}`! -/
theorem naFlatTransport_boundaryJets_zero (hd : 2 ≤ d)
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1)
    (C₁ C₂ : NAConnection d R)
    (hA₁n : ∀ x : Ed d, C₁.A x e₀ = 0)
    (hA₂n : ∀ x : Ed d, C₂.A x e₀ = 0)
    {W : Ed d → Ed d → R}
    (hW_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase d => W p.1 p.2))
    (hPDE : ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W z ξ) x ξ + (C₁.A x ξ + C₁.Φ x) * W x ξ -
        W x ξ * (C₂.A x ξ + C₂.Φ x) = 0)
    (hbd : ∀ y ξ : Ed d, ⟪y, e₀⟫ = 0 → ‖ξ‖ = 1 → W y ξ = 1) :
    ∀ k : ℕ, ∀ y : Ed d, ⟪y, e₀⟫ = 0 →
      (∀ v : Ed d,
          iteratedDeriv k (fun r : ℝ => (C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) v) 0 = 0) ∧
        iteratedDeriv k (fun r : ℝ => C₁.Φ (y + r • e₀) - C₂.Φ (y + r • e₀)) 0 = 0 ∧
        (∀ ξ : Ed d, ‖ξ‖ = 1 → iteratedDeriv k (fun r : ℝ => W (y + r • e₀) ξ - 1) 0 = 0) := by
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  set w : Ed d → Ed d → R := fun x ξ => W x ξ - 1
  have hw_pair_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase d => w p.1 p.2) :=
    hW_smooth.sub contDiff_const
  have hw_x_smooth : ∀ ξ : Ed d, ContDiff ℝ (⊤ : ℕ∞) (fun x => w x ξ) := fun ξ =>
    hw_pair_smooth.comp (contDiff_id.prodMk contDiff_const)
  have hmain : ∀ k : ℕ, ∀ y : Ed d, ⟪y, e₀⟫ = 0 →
      (∀ v : Ed d,
          iteratedDeriv k (fun r : ℝ => (C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) v) 0 = 0) ∧
        iteratedDeriv k (fun r : ℝ => C₁.Φ (y + r • e₀) - C₂.Φ (y + r • e₀)) 0 = 0 ∧
        (∀ ξ : Ed d, ‖ξ‖ = 1 → iteratedDeriv (k + 1) (fun r : ℝ => w (y + r • e₀) ξ) 0 = 0) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro y hy
      have hw_le_all : ∀ j ≤ k, ∀ y' : Ed d, ⟪y', e₀⟫ = 0 → ∀ ξ : Ed d, ‖ξ‖ = 1 →
          iteratedDeriv j (fun r : ℝ => w (y' + r • e₀) ξ) 0 = 0 := by
        intro j hj y' hy' ξ hξ
        cases j with
        | zero => simp [w, hbd y' ξ hy' hξ]
        | succ m => exact (ih m (Nat.lt_of_succ_le hj) y' hy').2.2 ξ hξ
      let A_k : Ed d →L[ℝ] R :=
        iteratedDeriv k (fun r : ℝ => C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) 0
      let Φ_k : R := iteratedDeriv k (fun r : ℝ => C₁.Φ (y + r • e₀) - C₂.Φ (y + r • e₀)) 0
      let w_next : Ed d → R := fun ξ => iteratedDeriv (k + 1) (fun r : ℝ => w (y + r • e₀) ξ) 0
      have hline_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => y + r • e₀) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hA_diff_smooth : ContDiff ℝ (⊤ : ℕ∞)
          (fun r : ℝ => C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) :=
        (C₁.smoothA.comp hline_smooth).sub (C₂.smoothA.comp hline_smooth)
      have hA_k_apply : ∀ v : Ed d,
          A_k v = iteratedDeriv k (fun r : ℝ => (C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) v) 0 :=
        fun v => (iteratedDeriv_clm_apply_val hA_diff_smooth v k).symm
      have hAnorm : A_k e₀ = 0 := by
        rw [hA_k_apply e₀]
        have hzero : (fun r : ℝ => (C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) e₀) = 0 := by
          funext r; simp [hA₁n, hA₂n]
        rw [hzero, iteratedDeriv_const_zero]
      have hw_next_cont : Continuous w_next := by
        have heq : w_next = fun ξ => (dirDeriv e₀)^[k + 1] (fun z => w z ξ) y := by
          funext ξ
          exact iteratedDeriv_line_eq_iterate_dirDeriv e₀ (k + 1) (hw_x_smooth ξ) y
        rw [heq]
        have hc := (contDiff_iterate_dirDeriv_pair e₀ (k + 1) hw_pair_smooth).continuous
        exact hc.comp (continuous_const.prodMk continuous_id)
      have hjet : ∀ ξ : Ed d, ⟪ξ, (ContinuousLinearMap.id ℝ (Ed d)) ξ⟫ = 1 →
          ⟪ξ, e₀⟫ • w_next ξ + A_k ((ContinuousLinearMap.id ℝ (Ed d)) ξ) + Φ_k = 0 := by
        intro ξ hξ_inner
        have hξ : ‖ξ‖ = 1 := by
          simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hξ_inner
          nlinarith [norm_nonneg ξ]
        set c : ℝ := ⟪ξ, e₀⟫
        set ξ_tan : Ed d := ξ - c • e₀
        have htan0 : ⟪ξ_tan, e₀⟫ = 0 := by
          simp only [ξ_tan, inner_sub_left, real_inner_smul_left, he₀_sq, mul_one, c, sub_self]
        have hξ_decomp : ξ = c • e₀ + ξ_tan := by simp [ξ_tan]
        set f_n : ℝ → R := fun r => c • dirDeriv e₀ (fun z => w z ξ) (y + r • e₀)
        set f_t : ℝ → R := fun r => dirDeriv ξ_tan (fun z => w z ξ) (y + r • e₀)
        set f_m1 : ℝ → R := fun r => (C₁.A (y + r • e₀) ξ + C₁.Φ (y + r • e₀)) * w (y + r • e₀) ξ
        set f_m2 : ℝ → R := fun r => w (y + r • e₀) ξ * (C₂.A (y + r • e₀) ξ + C₂.Φ (y + r • e₀))
        set f_A : ℝ → R := fun r => (C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) ξ
        set f_Φ : ℝ → R := fun r => C₁.Φ (y + r • e₀) - C₂.Φ (y + r • e₀)
        have hsum_zero : ∀ r : ℝ, f_n r + f_t r + f_m1 r - f_m2 r + (f_A r + f_Φ r) = 0 := by
          intro r
          set x := y + r • e₀
          have hp := hPDE x ξ hξ
          have hW_eq : W x ξ = w x ξ + 1 := by simp [w]
          have hfd_w : fderiv ℝ (fun z => W z ξ) x = fderiv ℝ (fun z => w z ξ) x := by
            have h1 : (fun z => W z ξ) = fun z => w z ξ + 1 := by funext z; simp [w]
            rw [h1]
            exact ((hw_x_smooth ξ).differentiable (by simp) x).hasFDerivAt.add_const (1 : R)
              |>.fderiv
          have hsplit : fderiv ℝ (fun z => w z ξ) x ξ =
              c • dirDeriv e₀ (fun z => w z ξ) x + dirDeriv ξ_tan (fun z => w z ξ) x := by
            calc fderiv ℝ (fun z => w z ξ) x ξ
                = fderiv ℝ (fun z => w z ξ) x (c • e₀ + ξ_tan) := congrArg _ hξ_decomp
              _ = c • dirDeriv e₀ (fun z => w z ξ) x + dirDeriv ξ_tan (fun z => w z ξ) x := by
                simp only [map_add, map_smul, dirDeriv]
          rw [hfd_w, hsplit, hW_eq] at hp
          simp only [f_n, f_t, f_m1, f_m2, f_A, f_Φ, sub_apply]
          have hgoal :
              c • dirDeriv e₀ (fun z => w z ξ) x + dirDeriv ξ_tan (fun z => w z ξ) x +
                (C₁.A x ξ + C₁.Φ x) * w x ξ - w x ξ * (C₂.A x ξ + C₂.Φ x) +
                (C₁.A x ξ - C₂.A x ξ + (C₁.Φ x - C₂.Φ x)) =
              c • dirDeriv e₀ (fun z => w z ξ) x + dirDeriv ξ_tan (fun z => w z ξ) x +
                (C₁.A x ξ + C₁.Φ x) * (w x ξ + 1) - (w x ξ + 1) * (C₂.A x ξ + C₂.Φ x) := by
            simp only [mul_add, add_mul, mul_one, one_mul]
            abel
          rw [hgoal]
          exact hp
        have hM1_smooth :
            ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => C₁.A (y + r • e₀) ξ + C₁.Φ (y + r • e₀)) :=
          ((C₁.smoothA.comp hline_smooth).clm_apply contDiff_const).add
            (C₁.smoothΦ.comp hline_smooth)
        have hM2_smooth :
            ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => C₂.A (y + r • e₀) ξ + C₂.Φ (y + r • e₀)) :=
          ((C₂.smoothA.comp hline_smooth).clm_apply contDiff_const).add
            (C₂.smoothΦ.comp hline_smooth)
        have hw_line_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => w (y + r • e₀) ξ) :=
          (hw_x_smooth ξ).comp hline_smooth
        have hfn_smooth : ContDiff ℝ (⊤ : ℕ∞) f_n :=
          (contDiff_const (c := c)).smul ((contDiff_dirDeriv e₀ (hw_x_smooth ξ)).comp hline_smooth)
        have hft_smooth : ContDiff ℝ (⊤ : ℕ∞) f_t :=
          (contDiff_dirDeriv ξ_tan (hw_x_smooth ξ)).comp hline_smooth
        have hfm1_smooth : ContDiff ℝ (⊤ : ℕ∞) f_m1 := hM1_smooth.mul hw_line_smooth
        have hfm2_smooth : ContDiff ℝ (⊤ : ℕ∞) f_m2 := hw_line_smooth.mul hM2_smooth
        have hfA_smooth : ContDiff ℝ (⊤ : ℕ∞) f_A := hA_diff_smooth.clm_apply contDiff_const
        have hfΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) f_Φ :=
          (C₁.smoothΦ.comp hline_smooth).sub (C₂.smoothΦ.comp hline_smooth)
        -- Evaluate the `k`-th normal derivative of each term at `r = 0`:
        have ht_fn : iteratedDeriv k f_n 0 = c • w_next ξ := by
          change iteratedDeriv k
            (c • fun r : ℝ => dirDeriv e₀ (fun z => w z ξ) (y + r • e₀)) 0 = c • w_next ξ
          rw [iteratedDeriv_const_smul_field]
          congr 1
          dsimp [w_next]
          rw [iteratedDeriv_line_eq_iterate_dirDeriv e₀ k (contDiff_dirDeriv e₀ (hw_x_smooth ξ)) y,
            iteratedDeriv_line_eq_iterate_dirDeriv e₀ (k + 1) (hw_x_smooth ξ) y,
            Function.iterate_succ_apply]
        have ht_ft : iteratedDeriv k f_t 0 = 0 := by
          dsimp [f_t]
          rw [iteratedDeriv_line_eq_iterate_dirDeriv e₀ k
              (contDiff_dirDeriv ξ_tan (hw_x_smooth ξ)) y,
            iterate_dirDeriv_comm e₀ ξ_tan k (hw_x_smooth ξ) y]
          set g : Ed d → R := (dirDeriv e₀)^[k] (fun z => w z ξ)
          have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
            contDiff_iterate_dirDeriv e₀ k (hw_x_smooth ξ)
          have hg_line_zero : (fun t : ℝ => g (y + t • ξ_tan)) = 0 := by
            funext t
            have hyt : ⟪y + t • ξ_tan, e₀⟫ = 0 := by
              rw [inner_add_left, real_inner_smul_left, hy, htan0, mul_zero, add_zero]
            have h1 := hw_le_all k le_rfl (y + t • ξ_tan) hyt ξ hξ
            rw [iteratedDeriv_line_eq_iterate_dirDeriv e₀ k (hw_x_smooth ξ) (y + t • ξ_tan)] at h1
            exact h1
          have hline : HasDerivAt (fun t : ℝ => y + t • ξ_tan) ξ_tan (0 : ℝ) := by
            simpa only [id_eq, one_smul] using
              ((hasDerivAt_id (0 : ℝ)).smul_const ξ_tan).const_add y
          have hgy : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • ξ_tan) := by
            simpa using (hg_smooth.differentiable (by simp) y).hasFDerivAt
          have hd1 : deriv (fun t : ℝ => g (y + t • ξ_tan)) 0 = fderiv ℝ g y ξ_tan :=
            (hgy.comp_hasDerivAt (0 : ℝ) hline).deriv
          have hd2 : deriv (fun t : ℝ => g (y + t • ξ_tan)) 0 = 0 := by
            rw [hg_line_zero]; simp
          exact hd1.symm.trans hd2
        have ht_fm1 : iteratedDeriv k f_m1 0 = 0 :=
          iteratedDeriv_mul_eq_zero_of_right hM1_smooth hw_line_smooth k
            (fun j hj => hw_le_all j hj y hy ξ hξ)
        have ht_fm2 : iteratedDeriv k f_m2 0 = 0 :=
          iteratedDeriv_mul_eq_zero_of_left hw_line_smooth hM2_smooth k
            (fun j hj => hw_le_all j hj y hy ξ hξ)
        have htot :
            iteratedDeriv k (fun r : ℝ =>
              f_n r + f_t r + f_m1 r - f_m2 r + (f_A r + f_Φ r)) 0 = 0 := by
          have h0 : (fun r : ℝ => f_n r + f_t r + f_m1 r - f_m2 r + (f_A r + f_Φ r)) = 0 :=
            funext hsum_zero
          rw [h0, iteratedDeriv_const_zero]
        have hlin :
            iteratedDeriv k (fun r : ℝ =>
              f_n r + f_t r + f_m1 r - f_m2 r + (f_A r + f_Φ r)) 0 =
            iteratedDeriv k f_n 0 + iteratedDeriv k f_t 0 + iteratedDeriv k f_m1 0 -
              iteratedDeriv k f_m2 0 + (iteratedDeriv k f_A 0 + iteratedDeriv k f_Φ 0) := by
          have h12 : ContDiff ℝ (⊤ : ℕ∞) (f_n + f_t) := hfn_smooth.add hft_smooth
          have h123 : ContDiff ℝ (⊤ : ℕ∞) ((f_n + f_t) + f_m1) := h12.add hfm1_smooth
          have h1234 : ContDiff ℝ (⊤ : ℕ∞) (((f_n + f_t) + f_m1) - f_m2) := h123.sub hfm2_smooth
          have h56 : ContDiff ℝ (⊤ : ℕ∞) (f_A + f_Φ) := hfA_smooth.add hfΦ_smooth
          have hA1 := iteratedDeriv_add (n := k) (x := (0 : ℝ))
            (h1234.contDiffAt.of_le (by simp)) (h56.contDiffAt.of_le (by simp))
          have hA2 := iteratedDeriv_sub (n := k) (x := (0 : ℝ))
            (h123.contDiffAt.of_le (by simp)) (hfm2_smooth.contDiffAt.of_le (by simp))
          have hA3 := iteratedDeriv_add (n := k) (x := (0 : ℝ))
            (h12.contDiffAt.of_le (by simp)) (hfm1_smooth.contDiffAt.of_le (by simp))
          have hA4 := iteratedDeriv_add (n := k) (x := (0 : ℝ))
            (hfn_smooth.contDiffAt.of_le (by simp)) (hft_smooth.contDiffAt.of_le (by simp))
          have hA5 := iteratedDeriv_add (n := k) (x := (0 : ℝ))
            (hfA_smooth.contDiffAt.of_le (by simp)) (hfΦ_smooth.contDiffAt.of_le (by simp))
          change iteratedDeriv k ((((f_n + f_t) + f_m1) - f_m2) + (f_A + f_Φ)) 0 = _
          rw [hA1, hA2, hA3, hA4, hA5]
        rw [hlin, ht_fn, ht_ft, ht_fm1, ht_fm2] at htot
        simp only [add_zero, sub_zero, ContinuousLinearMap.id_apply, hA_k_apply ξ] at htot ⊢
        simpa [f_A, f_Φ, Φ_k, c, add_assoc] using htot
      have hGsymm : ∀ u v : Ed d, ⟪(ContinuousLinearMap.id ℝ (Ed d)) u, v⟫ =
          ⟪u, (ContinuousLinearMap.id ℝ (Ed d)) v⟫ := fun _ _ => rfl
      have hGpos : ∀ u : Ed d, u ≠ 0 →
          0 < ⟪u, (ContinuousLinearMap.id ℝ (Ed d)) u⟫ := fun u hu => by
        simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr hu)
      obtain ⟨hA0, hΦ0, hw0'⟩ := boundaryJet_algebraic_step hd hGsymm hGpos he₀ rfl
        hAnorm Φ_k hw_next_cont hjet
      refine ⟨fun v => ?_, hΦ0, fun ξ hξ => ?_⟩
      · rw [← hA_k_apply v]; exact hA0 v
      · exact hw0' ξ (by simp [hξ])
  intro k y hy
  refine ⟨(hmain k y hy).1, (hmain k y hy).2.1, ?_⟩
  cases k with
  | zero => intro ξ hξ; simp [hbd y ξ hy hξ]
  | succ m => exact (hmain m y hy).2.2

end FlatPDEJets

end BoundaryJets

/-! ## Section 6: Concrete non-commuting unitary `SU(2) ↪ End_ℝ(ℝ⁴)` witness -/

section NonAbelianWitness

/-- Real operator algebra `End_ℝ(ℝ⁴)` carrying the quaternion / `SU(2)` representation. -/
abbrev Op4 := Ed 4 →L[ℝ] Ed 4

local instance : CompleteSpace Op4 := FiniteDimensional.completeSpace ℝ Op4

/-- First skew-adjoint `su(2)` generator `I` on `ℝ⁴` (`I² = -1`, `star I = -I`). -/
noncomputable def su2GenI : Op4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![-(x 1), x 0, -(x 3), x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- Second skew-adjoint `su(2)` generator `J` on `ℝ⁴`
(`J² = -1`, `star J = -J`, `I * J = -J * I`). -/
noncomputable def su2GenJ : Op4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![-(x 2), x 3, x 0, -(x 1)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

lemma su2GenI_sq : su2GenI * su2GenI = -1 := by
  ext x i
  fin_cases i <;> simp [su2GenI]

lemma su2GenJ_sq : su2GenJ * su2GenJ = -1 := by
  ext x i
  fin_cases i <;> simp [su2GenJ]

lemma su2GenI_mul_J : su2GenI * su2GenJ = -(su2GenJ * su2GenI) := by
  ext x i
  fin_cases i <;> simp [su2GenI, su2GenJ]

lemma su2GenI_mul_J_ne : su2GenI * su2GenJ ≠ su2GenJ * su2GenI := by
  intro h
  have h1 := congrArg (fun L : Op4 => (L (WithLp.toLp 2 ![1, 0, 0, 0])) 3) h
  simp [su2GenI, su2GenJ] at h1
  norm_num at h1

lemma su2GenI_star : star su2GenI = -su2GenI := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_right ℝ fun y => ?_
  change ⟪ContinuousLinearMap.adjoint su2GenI x, y⟫ = ⟪(-su2GenI) x, y⟫
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
    neg_apply, PiLp.neg_apply, su2GenI, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma su2GenJ_star : star su2GenJ = -su2GenJ := by
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_right ℝ fun y => ?_
  change ⟪ContinuousLinearMap.adjoint su2GenJ x, y⟫ = ⟪(-su2GenJ) x, y⟫
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
    neg_apply, PiLp.neg_apply, su2GenJ, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Concrete non-Abelian skew-adjoint 3D connection + Higgs field `(A, Φ)` in `su(2)`:
`A(x, v) = ⟪v, e₀⟫ • I` and `Φ(x) = J` (non-commuting!). -/
noncomputable def su2WitnessConn : NAConnection 3 Op4 where
  A _ := (innerSL ℝ (WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ))).smulRight su2GenI
  Φ _ := su2GenJ
  smoothA := contDiff_const
  smoothΦ := contDiff_const

/-- Concrete smooth boundary-fixing `SU(2)` gauge transformation on the closed unit ball
`{‖x‖ ≤ 1}` in `ℝ³`: `u(x) = cos(χ(x)) • 1 + sin(χ(x)) • I` with `χ(x) = (π/2) * (1 - ‖x‖²)`. -/
noncomputable def su2WitnessGauge : NAGauge 3 Op4 where
  u x :=
    Real.cos ((Real.pi / 2) * (1 - ⟪x, x⟫)) • (1 : Op4) +
      Real.sin ((Real.pi / 2) * (1 - ⟪x, x⟫)) • su2GenI
  uInv x :=
    Real.cos ((Real.pi / 2) * (1 - ⟪x, x⟫)) • (1 : Op4) -
      Real.sin ((Real.pi / 2) * (1 - ⟪x, x⟫)) • su2GenI
  smoothU := by
    have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => (Real.pi / 2) * (1 - ⟪x, x⟫)) :=
      contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id))
    exact ((Real.contDiff_cos.comp hχ).smul contDiff_const).add
      ((Real.contDiff_sin.comp hχ).smul contDiff_const)
  smoothUInv := by
    have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ed 3 => (Real.pi / 2) * (1 - ⟪x, x⟫)) :=
      contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id))
    exact ((Real.contDiff_cos.comp hχ).smul contDiff_const).sub
      ((Real.contDiff_sin.comp hχ).smul contDiff_const)
  mul_inv x := by
    have hcs := Real.cos_sq_add_sin_sq ((Real.pi / 2) * (1 - ⟪x, x⟫))
    rw [real_inner_self_eq_norm_sq] at hcs
    ext v i
    fin_cases i
    · simp [su2GenI]; linear_combination v.ofLp 0 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 1 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 2 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 3 * hcs
  inv_mul x := by
    have hcs := Real.cos_sq_add_sin_sq ((Real.pi / 2) * (1 - ⟪x, x⟫))
    rw [real_inner_self_eq_norm_sq] at hcs
    ext v i
    fin_cases i
    · simp [su2GenI]; linear_combination v.ofLp 0 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 1 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 2 * hcs
    · simp [su2GenI]; linear_combination v.ofLp 3 * hcs

/-- **Concrete Non-Abelian `SU(2)` Witness (Non-Vacuity):**
There exist genuinely non-commuting, skew-adjoint 3D connections + Higgs fields `C₁ ≠ C₂` in
`su(2) ⊂ End_ℝ(ℝ⁴)` whose parallel transport is unitary along every geodesic of EVERY smooth
cometric `G`, and which have IDENTICAL boundary scattering data on every geodesic chord entering
and exiting the unit sphere `{‖x‖ = 1}` inside `closedBall 0 R₀` (`1 ≤ R₀`). -/
theorem nonAbelian_su2_witness
    {G : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀) :
    let C₁ := su2WitnessConn
    let C₂ := gaugePullback su2WitnessGauge su2WitnessConn
    (∃ v : Ed 3, C₁.A 0 v * C₁.Φ 0 ≠ C₁.Φ 0 * C₁.A 0 v) ∧
    C₂.Φ 0 ≠ C₁.Φ 0 ∧
    (∀ q : Phase 3, ∀ t : ℝ,
      star (naTransport hG hR C₁ q t) * naTransport hG hR C₁ q t = 1 ∧
      naTransport hG hR C₁ q t * star (naTransport hG hR C₁ q t) = 1) ∧
    (∀ q : Phase 3, metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8) →
      ∀ T : ℝ, 0 ≤ T →
      (∀ s ∈ Icc 0 T, ‖(metricFlow hG hR s q).1‖ ≤ R₀) →
      ‖q.1‖ = 1 → ‖(metricFlow hG hR T q).1‖ = 1 →
      naTransport hG hR C₂ q T = naTransport hG hR C₁ q T) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ), ?_⟩
    have hinner : ⟪WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ),
        WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
    have hA : su2WitnessConn.A 0 (WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)) = su2GenI := by
      simp only [su2WitnessConn, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        hinner, one_smul]
    rw [hA]
    exact su2GenI_mul_J_ne
  · intro heq
    have hval := congrArg (fun L : Op4 => (L (WithLp.toLp 2 ![1, 0, 0, 0])) 2) heq
    simp [gaugePullback_Φ_apply, su2WitnessGauge, su2WitnessConn, su2GenI, su2GenJ] at hval
    norm_num at hval
  · intro q t
    refine naTransport_unitary hG hR su2WitnessConn ?_ ?_ q t
    · intro x v
      simp [su2WitnessConn, star_smul, su2GenI_star]
    · intro x
      exact su2GenJ_star
  · intro q hq T hT hin hbd0 hbdT
    refine scatteringData_gaugeInvariant hG hR su2WitnessGauge su2WitnessConn hq hT hin ?_ ?_
    · ext v i; simp [su2WitnessGauge, hbd0]
    · ext v i; simp [su2WitnessGauge, hbdT]

end NonAbelianWitness

end MathlibExt.Analysis.Scattering.NonAbelianXRay3D
