/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianXRay3D
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Global Real-Analytic Gauge Equivalence & Scattering-to-Transport Bridge for 3D Non-Abelian X-Ray

This module establishes two major unconditional results for the non-Abelian X-ray transform
(connection `A` + Higgs field `Φ` over any complete real normed algebra `R`, e.g. `GL(m, ℂ)` or
`U(m)`) in dimension `d ≥ 2` (with `d = 3` the primary target):

## Main results
1. **Gauge Group Laws (`gaugeInv`, `gaugeComp`, `gaugePullback_comp`,
   `gaugePullback_inv_cancel`):** exact contravariant group action of `NAGauge d R` on
   `NAConnection d R`.
2. **Global Real-Analytic Uniqueness in Normal Gauge (`naFlatTransport_globalAnalytic_uniqueness`)
   and Arbitrary-Gauge Global Equivalence (`naFlatTransport_globalAnalytic_gaugeEquiv`):**
   combining Rung 1's `naFlatTransport_boundaryJets_zero` with the 1D real-analytic identity
   theorem (`analytic_eq_zero_of_iteratedDeriv_zero`), any two smooth connections + Higgs fields
   in `d ≥ 2` whose normal-gauge pullbacks are real-analytic along normal rays and admit a smooth
   matrix transport solution `W` equal to `1` on `{⟪y, e₀⟫ = 0} × S^{d-1}` are **globally
   gauge-equivalent** on all of `ℝ^d` via a boundary-fixing smooth gauge `g` (zero smallness
   condition, arbitrary `GL(m, ℂ)` / Banach algebra `R`).
3. **Explicit Global Scattering-Data-to-Transport-Quotient Bridge on Euclidean Balls
   (`flatBallQuotient`, `flatBallQuotient_hasDerivAt`, `flatBallQuotient_eq_one_on_hyperplane`):**
   given any two smooth connections + Higgs fields supported in `ball 0 R₀` with identical flat
   boundary scattering data along all chords of `closedBall 0 R₀`, the explicit orthogonal-foot
   quotient `W(x, ξ) = U₁(⟪x, ξ⟫ + R₀; p(x, ξ) - R₀ ξ, ξ) U₂(⟪x, ξ⟫ + R₀; p(x, ξ) - R₀ ξ, ξ)⁻¹`
   is globally defined on all of `ℝ^d × S^{d-1}`, solves the exact flat non-Abelian transport
   ODE along every line, and equals `1` identically on every tangent hyperplane `{⟪y, e₀⟫ = -R₀}`.
-/

set_option autoImplicit false

@[expose] public section

open Real Metric Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MathlibExt.Analysis.ODE.LinearMatrixODE
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.NonAbelianXRay3D

namespace MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D

/-! ## Section 1: Gauge group laws (`gaugeInv`, `gaugeComp`, pullback covariance) -/

section GaugeGroup

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Inverse of a smooth gauge transformation `g`. -/
def gaugeInv (g : NAGauge d R) : NAGauge d R where
  u := g.uInv
  uInv := g.u
  smoothU := g.smoothUInv
  smoothUInv := g.smoothU
  mul_inv := g.inv_mul
  inv_mul := g.mul_inv

/-- Composition `(g₁ * g₂)(x) = g₁(x) * g₂(x)` of smooth gauge transformations. -/
def gaugeComp (g₁ g₂ : NAGauge d R) : NAGauge d R where
  u x := g₁.u x * g₂.u x
  uInv x := g₂.uInv x * g₁.uInv x
  smoothU := g₁.smoothU.mul g₂.smoothU
  smoothUInv := g₂.smoothUInv.mul g₁.smoothUInv
  mul_inv x := by
    calc g₁.u x * g₂.u x * (g₂.uInv x * g₁.uInv x)
        = g₁.u x * (g₂.u x * g₂.uInv x) * g₁.uInv x := by simp [mul_assoc]
      _ = g₁.u x * g₁.uInv x := by rw [g₂.mul_inv, mul_one]
      _ = 1 := g₁.mul_inv x
  inv_mul x := by
    calc g₂.uInv x * g₁.uInv x * (g₁.u x * g₂.u x)
        = g₂.uInv x * (g₁.uInv x * g₁.u x) * g₂.u x := by simp [mul_assoc]
      _ = g₂.uInv x * g₂.u x := by rw [g₁.inv_mul, mul_one]
      _ = 1 := g₂.inv_mul x

lemma fderiv_mul_apply {f₁ f₂ : Ed d → R} {x : Ed d}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (v : Ed d) :
    fderiv ℝ (fun y => f₁ y * f₂ y) x v = fderiv ℝ f₁ x v * f₂ x + f₁ x * fderiv ℝ f₂ x v := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun t : ℝ => f₁ (x + t • v)) (fderiv ℝ f₁ x v) 0 := by
    have hfd : HasFDerivAt f₁ (fderiv ℝ f₁ x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf₁.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun t : ℝ => f₂ (x + t • v)) (fderiv ℝ f₂ x v) 0 := by
    have hfd : HasFDerivAt f₂ (fderiv ℝ f₂ x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf₂.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have h12 : HasDerivAt (fun t : ℝ => f₁ (x + t • v) * f₂ (x + t • v))
      (fderiv ℝ (fun y => f₁ y * f₂ y) x v) 0 := by
    have hfd : HasFDerivAt (fun y => f₁ y * f₂ y)
        (fderiv ℝ (fun y => f₁ y * f₂ y) x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using (hf₁.fun_mul hf₂).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have hprod := h1.mul h2
  simp only [zero_smul, add_zero] at hprod
  exact h12.unique hprod

lemma fderiv_gauge_uInv_apply (g : NAGauge d R) (x v : Ed d) :
    fderiv ℝ g.uInv x v = -g.uInv x * fderiv ℝ g.u x v * g.uInv x := by
  have h1 : fderiv ℝ (fun y => g.uInv y * g.u y) x v = 0 := by
    have hconst : (fun y => g.uInv y * g.u y) = fun _ => (1 : R) := funext g.inv_mul
    rw [hconst, fderiv_const_apply]
    simp
  rw [fderiv_mul_apply (g.smoothUInv.differentiable (by simp) x)
    (g.smoothU.differentiable (by simp) x) v] at h1
  have h2 := congrArg (· * g.uInv x) h1
  simp only [add_mul, zero_mul, mul_assoc, g.mul_inv, mul_one] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  simpa [neg_mul, mul_assoc] using h3

/-- **Contravariant group action:** `g₂^* (g₁^* C) = (g₁ g₂)^* C` pointwise on both `A` and `Φ`. -/
theorem gaugePullback_comp (g₁ g₂ : NAGauge d R) (C : NAConnection d R) (x : Ed d) :
    (gaugePullback g₂ (gaugePullback g₁ C)).A x = (gaugePullback (gaugeComp g₁ g₂) C).A x ∧
      (gaugePullback g₂ (gaugePullback g₁ C)).Φ x = (gaugePullback (gaugeComp g₁ g₂) C).Φ x := by
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    simp only [gaugePullback_A_apply, gaugeComp]
    rw [fderiv_mul_apply (g₁.smoothU.differentiable (by simp) x)
      (g₂.smoothU.differentiable (by simp) x) v]
    have hcancel : g₂.uInv x * g₁.uInv x * (g₁.u x * fderiv ℝ g₂.u x v) =
        g₂.uInv x * fderiv ℝ g₂.u x v := by
      calc g₂.uInv x * g₁.uInv x * (g₁.u x * fderiv ℝ g₂.u x v)
          = g₂.uInv x * (g₁.uInv x * g₁.u x) * fderiv ℝ g₂.u x v := by simp [mul_assoc]
        _ = g₂.uInv x * fderiv ℝ g₂.u x v := by rw [g₁.inv_mul, mul_one]
    simp only [mul_add, add_mul, mul_assoc] at hcancel ⊢
    rw [hcancel]
    abel
  · simp only [gaugePullback_Φ_apply, gaugeComp, mul_assoc]

/-- **Gauge pullback inversion:** `(g⁻¹)^* (g^* C) = C` pointwise on both `A` and `Φ`. -/
theorem gaugePullback_inv_cancel (g : NAGauge d R) (C : NAConnection d R) (x : Ed d) :
    (gaugePullback (gaugeInv g) (gaugePullback g C)).A x = C.A x ∧
      (gaugePullback (gaugeInv g) (gaugePullback g C)).Φ x = C.Φ x := by
  have hcomp := gaugePullback_comp g (gaugeInv g) C x
  refine ⟨?_, ?_⟩
  · rw [hcomp.1]
    apply ContinuousLinearMap.ext
    intro v
    simp only [gaugePullback_A_apply, gaugeComp, gaugeInv]
    have h1 : (fun y => g.u y * g.uInv y) = fun _ => (1 : R) := funext g.mul_inv
    rw [h1, fderiv_const_apply, g.mul_inv]
    simp
  · rw [hcomp.2]
    simp only [gaugePullback_Φ_apply, gaugeComp, gaugeInv, g.mul_inv, one_mul, mul_one]

/-- **Gauge transformation of the flat matrix transport PDE:**
If `W` solves the flat transport PDE for `(C₁, C₂)`, then `W̃(x, ξ) = g₁(x)⁻¹ W(x, ξ) g₂(x)`
solves the exact flat transport PDE for `(gaugePullback g₁ C₁, gaugePullback g₂ C₂)`. -/
theorem flatTransport_gaugeTransform (g₁ g₂ : NAGauge d R) (C₁ C₂ : NAConnection d R)
    {W : Ed d → Ed d → R}
    (hW_diff : ∀ x ξ, DifferentiableAt ℝ (fun z => W z ξ) x)
    (hPDE : ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W z ξ) x ξ + (C₁.A x ξ + C₁.Φ x) * W x ξ -
        W x ξ * (C₂.A x ξ + C₂.Φ x) = 0) :
    let W' : Ed d → Ed d → R := fun x ξ => g₁.uInv x * W x ξ * g₂.u x
    ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W' z ξ) x ξ +
          ((gaugePullback g₁ C₁).A x ξ + (gaugePullback g₁ C₁).Φ x) * W' x ξ -
          W' x ξ * ((gaugePullback g₂ C₂).A x ξ + (gaugePullback g₂ C₂).Φ x) = 0 := by
  intro W' x ξ hξ
  have hg₁_d := g₁.smoothU.differentiable (by simp) x
  have hg₁i_d := g₁.smoothUInv.differentiable (by simp) x
  have hg₂_d := g₂.smoothU.differentiable (by simp) x
  have hW_d := hW_diff x ξ
  have hfd : fderiv ℝ (fun z => W' z ξ) x ξ =
      fderiv ℝ g₁.uInv x ξ * W x ξ * g₂.u x +
        g₁.uInv x * fderiv ℝ (fun z => W z ξ) x ξ * g₂.u x +
        g₁.uInv x * W x ξ * fderiv ℝ g₂.u x ξ := by
    have h1 := fderiv_mul_apply (hg₁i_d.fun_mul hW_d) hg₂_d ξ
    have h2 := fderiv_mul_apply hg₁i_d hW_d ξ
    change fderiv ℝ (fun z => (g₁.uInv z * W z ξ) * g₂.u z) x ξ = _
    rw [h1, h2]
    simp only [add_mul, mul_assoc]
  rw [hfd, fderiv_gauge_uInv_apply g₁ x ξ]
  simp only [W', gaugePullback_A_apply, gaugePullback_Φ_apply]
  have hp := congrArg (fun M : R => g₁.uInv x * M * g₂.u x) (hPDE x ξ hξ)
  simp only [mul_zero, zero_mul] at hp
  have hcancel1 : g₁.uInv x * (g₁.u x * (g₁.uInv x * W x ξ * g₂.u x)) =
      g₁.uInv x * W x ξ * g₂.u x := by
    calc g₁.uInv x * (g₁.u x * (g₁.uInv x * W x ξ * g₂.u x))
        = (g₁.uInv x * g₁.u x) * (g₁.uInv x * W x ξ * g₂.u x) := by simp [mul_assoc]
      _ = g₁.uInv x * W x ξ * g₂.u x := by rw [g₁.inv_mul, one_mul]
  have hcancel1' : ∀ M : R,
      g₁.uInv x * M * g₁.u x * (g₁.uInv x * W x ξ * g₂.u x) = g₁.uInv x * M * W x ξ * g₂.u x :=
    fun M => by
      calc g₁.uInv x * M * g₁.u x * (g₁.uInv x * W x ξ * g₂.u x)
          = g₁.uInv x * M * (g₁.u x * g₁.uInv x) * W x ξ * g₂.u x := by simp [mul_assoc]
        _ = g₁.uInv x * M * W x ξ * g₂.u x := by rw [g₁.mul_inv, mul_one]
  have hcancel2' : ∀ M : R,
      g₁.uInv x * W x ξ * g₂.u x * (g₂.uInv x * M) = g₁.uInv x * W x ξ * M := fun M => by
    calc g₁.uInv x * W x ξ * g₂.u x * (g₂.uInv x * M)
        = g₁.uInv x * W x ξ * (g₂.u x * g₂.uInv x) * M := by simp [mul_assoc]
      _ = g₁.uInv x * W x ξ * M := by rw [g₂.mul_inv, mul_one]
  have hcancel2'' : ∀ M : R,
      g₁.uInv x * W x ξ * g₂.u x * (g₂.uInv x * M * g₂.u x) =
        g₁.uInv x * W x ξ * M * g₂.u x := fun M => by
    calc g₁.uInv x * W x ξ * g₂.u x * (g₂.uInv x * M * g₂.u x)
        = g₁.uInv x * W x ξ * (g₂.u x * g₂.uInv x) * M * g₂.u x := by simp [mul_assoc]
      _ = g₁.uInv x * W x ξ * M * g₂.u x := by rw [g₂.mul_inv, mul_one]
  have hcancel_du :
      g₁.uInv x * fderiv ℝ g₁.u x ξ * (g₁.uInv x * W x ξ * g₂.u x) =
        g₁.uInv x * fderiv ℝ g₁.u x ξ * g₁.uInv x * W x ξ * g₂.u x := by
    simp [mul_assoc]
  rw [add_mul, add_mul, mul_add, mul_add, hcancel1' (C₁.A x ξ), hcancel1' (C₁.Φ x),
    hcancel2' (fderiv ℝ g₂.u x ξ), hcancel2'' (C₂.A x ξ), hcancel2'' (C₂.Φ x), hcancel_du]
  simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc] at hp ⊢
  rw [← hp]
  abel

end GaugeGroup

/-! ## Section 2: Global real-analytic non-Abelian X-ray gauge equivalence (`d ≥ 2`) -/

section GlobalAnalytic

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- **1D Real-Analytic Identity Principle from Vanishing Derivatives:**
an analytic function `f : ℝ → E` with all derivatives vanishing at `0` vanishes identically. -/
theorem analytic_eq_zero_of_iteratedDeriv_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : AnalyticOnNhd ℝ f univ) (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) :
    ∀ r : ℝ, f r = 0 := by
  have htop : analyticOrderAt f 0 = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf 0 (mem_univ 0))).2
        (fun i _ => h0 i)
    rw [← hn] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hev : f =ᶠ[𝓝 (0 : ℝ)] 0 := analyticOrderAt_eq_top.mp htop
  exact fun r => hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 0) hev (mem_univ r)

/-- **Global Real-Analytic Non-Abelian X-Ray Uniqueness in Normal Gauge (`d ≥ 2`, zero smallness):**
If `C₁, C₂` are connections + Higgs fields in normal gauge (`Cᵢ.A x e₀ = 0`) that are
real-analytic along normal rays `r ↦ y + r • e₀`, and there exists a smooth matrix transport
solution `W` equal to `1` on `{⟪y, e₀⟫ = 0} × S^{d-1}`, then `C₁.A = C₂.A` and `C₁.Φ = C₂.Φ`
everywhere on `ℝ^d`. -/
theorem naFlatTransport_globalAnalytic_uniqueness (hd : 2 ≤ d)
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1)
    (C₁ C₂ : NAConnection d R)
    (hA₁n : ∀ x : Ed d, C₁.A x e₀ = 0)
    (hA₂n : ∀ x : Ed d, C₂.A x e₀ = 0)
    (hA_ana : ∀ y v : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ => (C₁.A (y + r • e₀) - C₂.A (y + r • e₀)) v) univ)
    (hΦ_ana : ∀ y : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ => C₁.Φ (y + r • e₀) - C₂.Φ (y + r • e₀)) univ)
    {W : Ed d → Ed d → R}
    (hW_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase d => W p.1 p.2))
    (hPDE : ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W z ξ) x ξ + (C₁.A x ξ + C₁.Φ x) * W x ξ -
        W x ξ * (C₂.A x ξ + C₂.Φ x) = 0)
    (hbd : ∀ y ξ : Ed d, ⟪y, e₀⟫ = 0 → ‖ξ‖ = 1 → W y ξ = 1) :
    ∀ x : Ed d, C₁.A x = C₂.A x ∧ C₁.Φ x = C₂.Φ x := by
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have hjets := naFlatTransport_boundaryJets_zero hd he₀ C₁ C₂ hA₁n hA₂n hW_smooth hPDE hbd
  intro x
  set r : ℝ := ⟪x, e₀⟫
  set y : Ed d := x - r • e₀
  have hy : ⟪y, e₀⟫ = 0 := by
    simp only [y, inner_sub_left, real_inner_smul_left, he₀_sq, mul_one, r, sub_self]
  have hx_eq : y + r • e₀ = x := by simp [y]
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    have hzero := analytic_eq_zero_of_iteratedDeriv_zero (hA_ana y v hy)
      (fun k => (hjets k y hy).1 v) r
    rw [hx_eq, sub_apply] at hzero
    exact sub_eq_zero.mp hzero
  · have hzero := analytic_eq_zero_of_iteratedDeriv_zero (hΦ_ana y hy)
      (fun k => (hjets k y hy).2.1) r
    rw [hx_eq] at hzero
    exact sub_eq_zero.mp hzero

/-- **Global Real-Analytic Non-Abelian X-Ray Gauge Equivalence (`d ≥ 2`, arbitrary gauge, zero
smallness):**
Given arbitrary smooth connections + Higgs fields `C₁, C₂` and normal-gauge transformations
`g₁, g₂` (`gᵢ.u = 1` on `{⟪y, e₀⟫ = 0}`, killing the normal component of `gaugePullback gᵢ Cᵢ`)
whose normal-gauge pullbacks are real-analytic along normal rays, if there exists a smooth matrix
transport solution `W` with `W(y, ξ) = 1` on `{⟪y, e₀⟫ = 0} × S^{d-1}`, then `C₂` is **globally
gauge-equivalent** to `C₁` via the boundary-fixing smooth gauge `g = gaugeComp g₁ (gaugeInv g₂)`. -/
theorem naFlatTransport_globalAnalytic_gaugeEquiv (hd : 2 ≤ d)
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1)
    (C₁ C₂ : NAConnection d R) (g₁ g₂ : NAGauge d R)
    (hg₁_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₁.u y = 1)
    (hg₂_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₂.u y = 1)
    (hA₁n : ∀ x : Ed d, (gaugePullback g₁ C₁).A x e₀ = 0)
    (hA₂n : ∀ x : Ed d, (gaugePullback g₂ C₂).A x e₀ = 0)
    (hA_ana : ∀ y v : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ =>
        ((gaugePullback g₁ C₁).A (y + r • e₀) - (gaugePullback g₂ C₂).A (y + r • e₀)) v) univ)
    (hΦ_ana : ∀ y : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ =>
        (gaugePullback g₁ C₁).Φ (y + r • e₀) - (gaugePullback g₂ C₂).Φ (y + r • e₀)) univ)
    {W : Ed d → Ed d → R}
    (hW_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase d => W p.1 p.2))
    (hPDE : ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W z ξ) x ξ + (C₁.A x ξ + C₁.Φ x) * W x ξ -
        W x ξ * (C₂.A x ξ + C₂.Φ x) = 0)
    (hbd : ∀ y ξ : Ed d, ⟪y, e₀⟫ = 0 → ‖ξ‖ = 1 → W y ξ = 1) :
    let g := gaugeComp g₁ (gaugeInv g₂)
    (∀ y : Ed d, ⟪y, e₀⟫ = 0 → g.u y = 1) ∧
    (∀ x : Ed d, C₂.A x = (gaugePullback g C₁).A x ∧ C₂.Φ x = (gaugePullback g C₁).Φ x) := by
  dsimp only
  set C₁' := gaugePullback g₁ C₁
  set C₂' := gaugePullback g₂ C₂
  set W' : Ed d → Ed d → R := fun x ξ => g₁.uInv x * W x ξ * g₂.u x
  have hW'_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase d => W' p.1 p.2) :=
    ((g₁.smoothUInv.comp contDiff_fst).mul hW_smooth).mul (g₂.smoothU.comp contDiff_fst)
  have hW_diff : ∀ x ξ, DifferentiableAt ℝ (fun z => W z ξ) x := fun x ξ =>
    (hW_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  have hPDE' := flatTransport_gaugeTransform g₁ g₂ C₁ C₂ hW_diff hPDE
  have hg₁i_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₁.uInv y = 1 := fun y hy => by
    have h := g₁.inv_mul y; rwa [hg₁_bd y hy, mul_one] at h
  have hg₂i_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₂.uInv y = 1 := fun y hy => by
    have h := g₂.inv_mul y; rwa [hg₂_bd y hy, mul_one] at h
  have hbd' : ∀ y ξ : Ed d, ⟪y, e₀⟫ = 0 → ‖ξ‖ = 1 → W' y ξ = 1 := fun y ξ hy hξ => by
    simp only [W', hg₁i_bd y hy, hbd y ξ hy hξ, hg₂_bd y hy, one_mul]
  have heq' := naFlatTransport_globalAnalytic_uniqueness hd he₀ C₁' C₂' hA₁n hA₂n
    hA_ana hΦ_ana hW'_smooth hPDE' hbd'
  refine ⟨fun y hy => ?_, fun x => ?_⟩
  · simp only [gaugeComp, gaugeInv, hg₁_bd y hy, hg₂i_bd y hy, mul_one]
  · have hC1_eq : (gaugePullback g₁ C₁).A x = (gaugePullback g₂ C₂).A x := (heq' x).1
    have hΦ1_eq : (gaugePullback g₁ C₁).Φ x = (gaugePullback g₂ C₂).Φ x := (heq' x).2
    have hinv2 := gaugePullback_inv_cancel g₂ C₂ x
    have hcomp1 := gaugePullback_comp g₁ (gaugeInv g₂) C₁ x
    refine ⟨?_, ?_⟩
    · rw [← hcomp1.1, ← hinv2.1]
      apply ContinuousLinearMap.ext
      intro v
      have hL := gaugePullback_A_apply (gaugeInv g₂) (gaugePullback g₂ C₂) x v
      have hR := gaugePullback_A_apply (gaugeInv g₂) (gaugePullback g₁ C₁) x v
      rw [hL, hR, hC1_eq]
    · rw [← hcomp1.2, ← hinv2.2]
      have hL := gaugePullback_Φ_apply (gaugeInv g₂) (gaugePullback g₂ C₂) x
      have hR := gaugePullback_Φ_apply (gaugeInv g₂) (gaugePullback g₁ C₁) x
      rw [hL, hR, hΦ1_eq]

end GlobalAnalytic

/-! ## Section 3: Explicit flat-ball scattering-data-to-transport-quotient bridge -/

section FlatBallScatteringBridge

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Attenuation of `C` along the straight line `s ↦ p + s • ξ`. -/
noncomputable def flatLineAtten (C : NAConnection d R) (p ξ : Ed d) (s : ℝ) : R :=
  C.A (p + s • ξ) ξ + C.Φ (p + s • ξ)

omit [CompleteSpace R] in
lemma continuous_flatLineAtten (C : NAConnection d R) (p ξ : Ed d) :
    Continuous (flatLineAtten C p ξ) := by
  have hline : Continuous (fun s : ℝ => p + s • ξ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact ((C.smoothA.continuous.comp hline).clm_apply continuous_const).add
    (C.smoothΦ.continuous.comp hline)

/-- Flat straight-line Peano–Baker parallel transport from `p` along `ξ`. -/
noncomputable def flatTransport (C : NAConnection d R) (p ξ : Ed d) (t : ℝ) : R :=
  peanoBaker (flatLineAtten C p ξ) t

/-- Inverse flat straight-line Peano–Baker parallel transport from `p` along `ξ`. -/
noncomputable def flatTransportInv (C : NAConnection d R) (p ξ : Ed d) (t : ℝ) : R :=
  peanoBakerInv (flatLineAtten C p ξ) t

/-- **Canonical orthogonal-foot transport quotient** on `ℝ^d × S^{d-1}` for connections supported
in `ball 0 R₀`:
`W(x, ξ) = U₁(⟪x, ξ⟫ + R₀; p(x, ξ) - R₀ ξ, ξ) * U₂(⟪x, ξ⟫ + R₀; p(x, ξ) - R₀ ξ, ξ)⁻¹`
where `p(x, ξ) = x - ⟪x, ξ⟫ • ξ` is the closest point to `0` on the line through `x` along `ξ`. -/
noncomputable def flatBallQuotient (C₁ C₂ : NAConnection d R) (R₀ : ℝ) (x ξ : Ed d) : R :=
  let p : Ed d := x - ⟪x, ξ⟫ • ξ
  flatTransport C₁ (p - R₀ • ξ) ξ (⟪x, ξ⟫ + R₀) *
    flatTransportInv C₂ (p - R₀ • ξ) ξ (⟪x, ξ⟫ + R₀)

/-- If `M(s) = 0` for all `s` between `a` and `b`, then `peanoBaker M` is constant between `a`
and `b`. -/
lemma peanoBaker_eq_of_zero_on {M : ℝ → R} (hM : Continuous M) {a b : ℝ}
    (hzero : ∀ s ∈ uIcc a b, M s = 0) :
    peanoBaker M b = peanoBaker M a := by
  rcases le_total a b with hab | hba
  · set Z : ℝ → R := fun s => peanoBaker M s - peanoBaker M a
    have hZd : ∀ s ∈ Icc a b, HasDerivAt Z (0 * Z s + Z s * 0) s := fun s hs => by
      have hd := (peanoBaker_hasDerivAt hM s).fun_sub (hasDerivAt_const s (peanoBaker M a))
      have hMs : M s = 0 := hzero s (by rwa [uIcc_of_le hab])
      simpa [Z, hMs] using hd
    have h0 := twoSidedLinearODE_eq_zero (a := a) (b := b) (t₀ := a) ⟨le_rfl, hab⟩
      continuousOn_const continuousOn_const
      (fun s hs => (hZd s hs).continuousAt.continuousWithinAt) hZd (sub_self _) b ⟨hab, le_rfl⟩
    exact sub_eq_zero.mp h0
  · set Z : ℝ → R := fun s => peanoBaker M s - peanoBaker M a
    have hZd : ∀ s ∈ Icc b a, HasDerivAt Z (0 * Z s + Z s * 0) s := fun s hs => by
      have hd := (peanoBaker_hasDerivAt hM s).fun_sub (hasDerivAt_const s (peanoBaker M a))
      have hMs : M s = 0 := hzero s (by rwa [uIcc_of_ge hba])
      simpa [Z, hMs] using hd
    have h0 := twoSidedLinearODE_eq_zero (a := b) (b := a) (t₀ := a) ⟨hba, le_rfl⟩
      continuousOn_const continuousOn_const
      (fun s hs => (hZd s hs).continuousAt.continuousWithinAt) hZd (sub_self _) b ⟨le_rfl, hba⟩
    exact sub_eq_zero.mp h0

/-- **Exact flat non-Abelian transport ODE everywhere on `ℝ^d × S^{d-1}`:**
along every unit-speed line `τ ↦ x + τ • ξ`, `flatBallQuotient` satisfies the matrix transport ODE
at `τ = 0` with zero cutoff or exit-time singularities. -/
theorem flatBallQuotient_hasDerivAt (C₁ C₂ : NAConnection d R) (R₀ : ℝ)
    {x ξ : Ed d} (hξ : ‖ξ‖ = 1) :
    HasDerivAt (fun τ : ℝ => flatBallQuotient C₁ C₂ R₀ (x + τ • ξ) ξ)
      (-(C₁.A x ξ + C₁.Φ x) * flatBallQuotient C₁ C₂ R₀ x ξ +
        flatBallQuotient C₁ C₂ R₀ x ξ * (C₂.A x ξ + C₂.Φ x)) 0 := by
  have hξ_sq : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  set p : Ed d := x - ⟪x, ξ⟫ • ξ
  have hp_inv : ∀ τ : ℝ, (x + τ • ξ) - ⟪x + τ • ξ, ξ⟫ • ξ = p := fun τ => by
    have hinner : ⟪x + τ • ξ, ξ⟫ = ⟪x, ξ⟫ + τ := by
      rw [inner_add_left, real_inner_smul_left, hξ_sq, mul_one]
    rw [hinner, add_smul]
    simp only [p]
    abel
  have hinner_shift : ∀ τ : ℝ, ⟪x + τ • ξ, ξ⟫ + R₀ = (⟪x, ξ⟫ + R₀) + τ := fun τ => by
    rw [inner_add_left, real_inner_smul_left, hξ_sq, mul_one]; ring
  let addT : ℝ → ℝ := fun τ => (⟪x, ξ⟫ + R₀) + τ
  have hfun : (fun τ : ℝ => flatBallQuotient C₁ C₂ R₀ (x + τ • ξ) ξ) =
      (fun t : ℝ =>
        peanoBaker (flatLineAtten C₁ (p - R₀ • ξ) ξ) t *
          peanoBakerInv (flatLineAtten C₂ (p - R₀ • ξ) ξ) t) ∘ addT := by
    funext τ
    simp only [Function.comp_apply, addT, flatBallQuotient, flatTransport, flatTransportInv,
      hp_inv, hinner_shift]
  rw [hfun]
  have hd_q : HasDerivAt
      (fun t : ℝ =>
        peanoBaker (flatLineAtten C₁ (p - R₀ • ξ) ξ) t *
          peanoBakerInv (flatLineAtten C₂ (p - R₀ • ξ) ξ) t)
      (-flatLineAtten C₁ (p - R₀ • ξ) ξ (⟪x, ξ⟫ + R₀) *
          (peanoBaker (flatLineAtten C₁ (p - R₀ • ξ) ξ) (⟪x, ξ⟫ + R₀) *
            peanoBakerInv (flatLineAtten C₂ (p - R₀ • ξ) ξ) (⟪x, ξ⟫ + R₀)) +
        (peanoBaker (flatLineAtten C₁ (p - R₀ • ξ) ξ) (⟪x, ξ⟫ + R₀) *
            peanoBakerInv (flatLineAtten C₂ (p - R₀ • ξ) ξ) (⟪x, ξ⟫ + R₀)) *
          flatLineAtten C₂ (p - R₀ • ξ) ξ (⟪x, ξ⟫ + R₀))
      (addT 0) := by
    simpa [addT, add_zero] using peanoBaker_quotient_hasDerivAt
      (continuous_flatLineAtten C₁ (p - R₀ • ξ) ξ)
      (continuous_flatLineAtten C₂ (p - R₀ • ξ) ξ) (⟪x, ξ⟫ + R₀)
  have hadd : HasDerivAt addT 1 0 := by
    simpa [addT] using (hasDerivAt_id (0 : ℝ)).const_add (⟪x, ξ⟫ + R₀)
  have hcomp := hd_q.hasFDerivAt.comp_hasDerivAt 0 hadd
  have hpt : (p - R₀ • ξ) + (⟪x, ξ⟫ + R₀) • ξ = x := by
    simp only [p, add_smul]
    abel
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, flatLineAtten, hpt,
    flatBallQuotient, flatTransport, flatTransportInv] using hcomp

/-- **Boundary value `W = 1` on every tangent hyperplane `{⟪y, e₀⟫ = -R₀}` from equal scattering
data across `ball 0 R₀`:**
if `C₁, C₂` vanish outside `ball 0 R₀` and have equal flat scattering data along all chords
`[-R₀, R₀]` of `closedBall 0 R₀`, then `flatBallQuotient C₁ C₂ R₀ y ξ = 1` for EVERY `y` on the
tangent hyperplane `{⟪y, e₀⟫ = -R₀}` and EVERY unit direction `ξ` (`‖ξ‖ = 1`). -/
theorem flatBallQuotient_eq_one_on_hyperplane (C₁ C₂ : NAConnection d R) {R₀ : ℝ} (hR : 0 < R₀)
    (hsupp₁ : ∀ x : Ed d, R₀ ≤ ‖x‖ → C₁.A x = 0 ∧ C₁.Φ x = 0)
    (hsupp₂ : ∀ x : Ed d, R₀ ≤ ‖x‖ → C₂.A x = 0 ∧ C₂.Φ x = 0)
    (hscat : ∀ p ξ : Ed d, ⟪p, ξ⟫ = 0 → ‖ξ‖ = 1 →
      flatTransport C₁ (p - R₀ • ξ) ξ (2 * R₀) = flatTransport C₂ (p - R₀ • ξ) ξ (2 * R₀))
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1)
    {y ξ : Ed d} (hy : ⟪y, e₀⟫ = -R₀) (hξ : ‖ξ‖ = 1) :
    flatBallQuotient C₁ C₂ R₀ y ξ = 1 := by
  have hξ_sq : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξ, one_pow]
  set p : Ed d := y - ⟪y, ξ⟫ • ξ
  have hpξ : ⟪p, ξ⟫ = 0 := by
    simp only [p, inner_sub_left, real_inner_smul_left, hξ_sq, mul_one, sub_self]
  set t₀ : ℝ := ⟪y, ξ⟫ + R₀
  have hline_pt : ∀ s : ℝ, (p - R₀ • ξ) + s • ξ = y + (s - t₀) • ξ := fun s => by
    simp only [p, t₀, sub_smul, add_smul]; abel
  -- Check that a point `z` with `⟪z, e₀⟫ ≤ -R₀` has `R₀ ≤ ‖z‖` (since `‖e₀‖ = 1`):
  have hnorm_of_le : ∀ z : Ed d, ⟪z, e₀⟫ ≤ -R₀ → R₀ ≤ ‖z‖ := fun z hz => by
    have hcs := abs_real_inner_le_norm z e₀
    rw [he₀, mul_one] at hcs
    have habs : R₀ ≤ |⟪z, e₀⟫| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact le_trans habs hcs
  have hnorm_ge_of_s : ∀ s : ℝ, R₀ ≤ |s - R₀| → R₀ ≤ ‖(p - R₀ • ξ) + s • ξ‖ := fun s hs => by
    have heq : (p - R₀ • ξ) + s • ξ = p + (s - R₀) • ξ := by
      simp only [sub_smul]; abel
    rw [heq]
    have hsq : ‖p + (s - R₀) • ξ‖ ^ 2 = ‖p‖ ^ 2 + (s - R₀) ^ 2 := by
      have hξp : ⟪ξ, p⟫ = 0 := by rw [real_inner_comm, hpξ]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hpξ, hξp, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hξ, mul_one, sq_abs]
      ring
    have h1 : R₀ ^ 2 ≤ (s - R₀) ^ 2 := by
      rw [← sq_abs (s - R₀)]
      exact sq_le_sq' (by linarith) hs
    have h2 : R₀ ^ 2 ≤ ‖p + (s - R₀) • ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖p‖]
    nlinarith [norm_nonneg (p + (s - R₀) • ξ)]
  -- Show `flatTransport C₁ (p - R₀ • ξ) ξ t₀ = flatTransport C₂ (p - R₀ • ξ) ξ t₀`:
  suffices hEq : flatTransport C₁ (p - R₀ • ξ) ξ t₀ = flatTransport C₂ (p - R₀ • ξ) ξ t₀ by
    simp only [flatBallQuotient, flatTransport, flatTransportInv] at hEq ⊢
    change peanoBaker (flatLineAtten C₁ (p - R₀ • ξ) ξ) t₀ *
        peanoBakerInv (flatLineAtten C₂ (p - R₀ • ξ) ξ) t₀ = 1
    rw [hEq]
    exact peanoBaker_mul_peanoBakerInv (continuous_flatLineAtten C₂ (p - R₀ • ξ) ξ) t₀
  rcases le_or_gt 0 ⟪ξ, e₀⟫ with hξ_ge | hξ_lt
  · -- Case 1: `0 ≤ ⟪ξ, e₀⟫` → for every `s` between `0` and `t₀`, `‖line(s)‖ ≥ R₀`:
    have hout : ∀ s ∈ uIcc 0 t₀, R₀ ≤ ‖(p - R₀ • ξ) + s • ξ‖ := by
      intro s hs
      rcases le_total 0 t₀ with ht0 | ht0
      · rw [uIcc_of_le ht0] at hs
        refine hnorm_of_le _ ?_
        rw [hline_pt s, inner_add_left, real_inner_smul_left, hy]
        nlinarith [hs.2, hξ_ge]
      · rw [uIcc_of_ge ht0] at hs
        refine hnorm_ge_of_s s ?_
        rw [abs_of_nonpos (by linarith [hs.2, ht0])]
        linarith [hs.2, ht0]
    have h1 := peanoBaker_eq_of_zero_on (continuous_flatLineAtten C₁ (p - R₀ • ξ) ξ)
      (fun s hs => by
        obtain ⟨hA, hΦ⟩ := hsupp₁ _ (hout s hs)
        simp [flatLineAtten, hA, hΦ])
    have h2 := peanoBaker_eq_of_zero_on (continuous_flatLineAtten C₂ (p - R₀ • ξ) ξ)
      (fun s hs => by
        obtain ⟨hA, hΦ⟩ := hsupp₂ _ (hout s hs)
        simp [flatLineAtten, hA, hΦ])
    simp only [flatTransport]
    rw [h1, h2, peanoBaker_zero, peanoBaker_zero]
  · -- Case 2: `⟪ξ, e₀⟫ < 0` → for every `s` between `2 * R₀` and `t₀`, `‖line(s)‖ ≥ R₀`:
    have hout : ∀ s ∈ uIcc (2 * R₀) t₀, R₀ ≤ ‖(p - R₀ • ξ) + s • ξ‖ := by
      intro s hs
      rcases le_total (2 * R₀) t₀ with ht0 | ht0
      · rw [uIcc_of_le ht0] at hs
        refine hnorm_ge_of_s s ?_
        rw [abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.1]
      · rw [uIcc_of_ge ht0] at hs
        refine hnorm_of_le _ ?_
        rw [hline_pt s, inner_add_left, real_inner_smul_left, hy]
        nlinarith [hs.1, hξ_lt]
    have h1 := peanoBaker_eq_of_zero_on (continuous_flatLineAtten C₁ (p - R₀ • ξ) ξ)
      (fun s hs => by
        obtain ⟨hA, hΦ⟩ := hsupp₁ _ (hout s hs)
        simp [flatLineAtten, hA, hΦ])
    have h2 := peanoBaker_eq_of_zero_on (continuous_flatLineAtten C₂ (p - R₀ • ξ) ξ)
      (fun s hs => by
        obtain ⟨hA, hΦ⟩ := hsupp₂ _ (hout s hs)
        simp [flatLineAtten, hA, hΦ])
    simp only [flatTransport] at hscat ⊢
    rw [h1, h2]
    exact hscat p ξ hpξ hξ

end FlatBallScatteringBridge

end MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D
