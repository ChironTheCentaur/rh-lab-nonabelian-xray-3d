/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D
import MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D
import MathlibExt.Analysis.Scattering.NonAbelianXRay3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace NonAbelianXRay3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 := Ed 2
abbrev R3 := Ed 3
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable def e2 (j : Fin 2) : R2 := EuclideanSpace.single j 1
def mk2 (a b : ℝ) : R2 := WithLp.toLp 2 ![a, b]
def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]
def xy2 (p : R3) : R2 := mk2 (p 0) (p 1)
noncomputable def dR (j : Fin 3) (u : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ u p (b3 j)
noncomputable def d2 (k : Fin 2) (f : R2 → ℝ) (q : R2) : ℝ := fderiv ℝ f q (e2 k)
noncomputable def gaussCurv2D (μ : R2 → ℝ) (q : R2) : ℝ :=
  -Real.exp (-2 * μ q) * (d2 0 (d2 0 μ) q + d2 1 (d2 1 μ) q)
noncomputable def vfV (u : R3 → ℝ) (p : R3) : ℝ := dR 2 u p
noncomputable def vfX (μ : R2 → ℝ) (u : R3 → ℝ) (p : R3) : ℝ :=
  Real.exp (-μ (xy2 p)) * (Real.cos (p 2) * dR 0 u p + Real.sin (p 2) * dR 1 u p +
    (-d2 0 μ (xy2 p) * Real.sin (p 2) + d2 1 μ (xy2 p) * Real.cos (p 2)) * dR 2 u p)
noncomputable def smInner (L : ℝ) (μ : R2 → ℝ) (f g : R3 → ℝ) : ℝ :=
  ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
    f (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))
noncomputable def smNormSq (L : ℝ) (μ : R2 → ℝ) (f : R3 → ℝ) : ℝ := smInner L μ f f
def IsPestovAdmissible (L : ℝ) (u : R3 → ℝ) : Prop :=
  (∀ x y θ : ℝ, u (mk3 x y (θ + 2 * Real.pi)) = u (mk3 x y θ)) ∧
  (∀ y θ : ℝ, u (mk3 (L / 2) y θ) = 0 ∧ u (mk3 (-L / 2) y θ) = 0) ∧
  (∀ x θ : ℝ, u (mk3 x (L / 2) θ) = 0 ∧ u (mk3 x (-L / 2) θ) = 0)
def frobSq {m : ℕ} (M : MatR m) : ℝ := ∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2
noncomputable def matVfX {m : ℕ} (μ : R2 → ℝ) (U : R3 → MatR m) (p : R3) : MatR m := fun i j => vfX μ (fun z => U z i j) p
def IsMatPestovAdmissible {m : ℕ} (L : ℝ) (U : R3 → MatR m) : Prop := ∀ i j : Fin m, IsPestovAdmissible L (fun p => U p i j)
noncomputable def matConnEval2D {m : ℕ} (μ : R2 → ℝ) (A₀ A₁ Φ : R2 → MatR m) (p : R3) : MatR m :=
  Real.exp (-μ (xy2 p)) • (Real.cos (p 2) • A₀ (xy2 p) + Real.sin (p 2) • A₁ (xy2 p)) + Φ (xy2 p)
noncomputable def naSmoothMeffSq (M_μ M_A M_Φ : ℝ) : ℝ := 8 * ((2 * Real.pi) ^ 2 + 2) * M_μ ^ 2 * M_A ^ 2 + 16 * M_Φ ^ 2

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ := 1 / 2 * ⟪q.2, G q.1 q.2⟫
noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))
noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))
noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d := (momGrad H q, -posGrad H q)
noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) := ⟨R, R + 1, hR, by linarith⟩
noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q
noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t

structure NAConnection (d : ℕ) (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] where
  A : Ed d → Ed d →L[ℝ] R
  Φ : Ed d → R
  smoothA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A
  smoothΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ

structure NAGauge (d : ℕ) (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] where
  u : Ed d → R
  uInv : Ed d → R
  smoothU : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u
  smoothUInv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) uInv
  mul_inv : ∀ x, u x * uInv x = 1
  inv_mul : ∀ x, uInv x * u x = 1

noncomputable def atten {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (G : Ed d → Ed d →L[ℝ] Ed d) (C : NAConnection d R) (q : Phase d) : R := C.A q.1 (G q.1 q.2) + C.Φ q.1
noncomputable def naTransportEps {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (G : Ed d → Ed d →L[ℝ] Ed d) {R₀ : ℝ} (hR : 0 < R₀) (C : NAConnection d R) (q : Phase d) (t : ℝ) : R :=
  Classical.epsilon (fun U : ℝ → R => U 0 = 1 ∧ ∀ s, HasDerivAt U (-(atten G C (hamFlowEps (metricHam G) hR s q)) * U s) s) t
noncomputable def gaugePullback {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (g : NAGauge d R) (C : NAConnection d R) : NAConnection d R where
  A x := (ContinuousLinearMap.mul ℝ R (g.uInv x)).comp (fderiv ℝ g.u x) +
    ((ContinuousLinearMap.mul ℝ R).flip (g.u x)).comp ((ContinuousLinearMap.mul ℝ R (g.uInv x)).comp (C.A x))
  Φ x := g.uInv x * C.Φ x * g.u x
  smoothA := ((ContinuousLinearMap.mul ℝ R).contDiff.comp g.smoothUInv |>.clm_comp (g.smoothU.fderiv_right (by simp))).add
    ((((ContinuousLinearMap.mul ℝ R).flip).contDiff.comp g.smoothU).clm_comp (((ContinuousLinearMap.mul ℝ R).contDiff.comp g.smoothUInv).clm_comp C.smoothA))
  smoothΦ := (g.smoothUInv.mul C.smoothΦ).mul g.smoothU
def gaugeInv {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (g : NAGauge d R) : NAGauge d R where
  u := g.uInv; uInv := g.u; smoothU := g.smoothUInv; smoothUInv := g.smoothU; mul_inv := g.inv_mul; inv_mul := g.mul_inv
def gaugeComp {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (g₁ g₂ : NAGauge d R) : NAGauge d R where
  u x := g₁.u x * g₂.u x; uInv x := g₂.uInv x * g₁.uInv x
  smoothU := g₁.smoothU.mul g₂.smoothU; smoothUInv := g₂.smoothUInv.mul g₁.smoothUInv
  mul_inv x := by rw [mul_assoc, ← mul_assoc (g₂.u x), g₂.mul_inv, one_mul, g₁.mul_inv]
  inv_mul x := by rw [mul_assoc, ← mul_assoc (g₁.uInv x), g₁.inv_mul, one_mul, g₂.inv_mul]

abbrev Op4 := Ed 4 →L[ℝ] Ed 4
noncomputable def su2GenI : Op4 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 ![-(x 1), x 0, -(x 3), x 2]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
noncomputable def su2GenJ : Op4 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 ![-(x 2), x 3, x 0, -(x 1)]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
noncomputable def su2WitnessConn : NAConnection 3 Op4 where
  A _ := (innerSL ℝ (WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ))).smulRight su2GenI
  Φ _ := su2GenJ; smoothA := contDiff_const; smoothΦ := contDiff_const
noncomputable def su2WitnessGauge : NAGauge 3 Op4 where
  u x := Real.cos ((Real.pi / 2) * (1 - ⟪x, x⟫)) • (1 : Op4) + Real.sin ((Real.pi / 2) * (1 - ⟪x, x⟫)) • su2GenI
  uInv x := Real.cos ((Real.pi / 2) * (1 - ⟪x, x⟫)) • (1 : Op4) - Real.sin ((Real.pi / 2) * (1 - ⟪x, x⟫)) • su2GenI
  smoothU := ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const)
  smoothUInv := ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)))).smul contDiff_const)
  mul_inv x := by
    have hI : su2GenI * su2GenI = -1 := by ext v i; fin_cases i <;> simp [su2GenI]
    set t := (Real.pi / 2) * (1 - ⟪x, x⟫)
    have h1 : (Real.cos t • (1 : Op4) + Real.sin t • su2GenI) * (Real.cos t • (1 : Op4) - Real.sin t • su2GenI) =
        (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : Op4) := by
      simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hI, smul_neg]
      rw [← sub_eq_add_neg, sub_neg_eq_add, add_sub_assoc, sub_self, add_zero, ← add_smul, sq, sq]
    rw [h1, Real.cos_sq_add_sin_sq, one_smul]
  inv_mul x := by
    have hI : su2GenI * su2GenI = -1 := by ext v i; fin_cases i <;> simp [su2GenI]
    set t := (Real.pi / 2) * (1 - ⟪x, x⟫)
    have h1 : (Real.cos t • (1 : Op4) - Real.sin t • su2GenI) * (Real.cos t • (1 : Op4) + Real.sin t • su2GenI) =
        (Real.cos t ^ 2 + Real.sin t ^ 2) • (1 : Op4) := by
      simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hI, smul_neg]
      rw [← sub_eq_add_neg, sub_neg_eq_add, add_sub_assoc, add_comm (Real.cos t * Real.sin t • su2GenI), sub_self, add_zero, ← add_smul, sq, sq]
    rw [h1, Real.cos_sq_add_sin_sq, one_smul]

section Bridge

private lemma toExtCometric {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G :=
  ⟨hG.smooth, hG.symm, hG.pos⟩

private def toExtConn {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (C : NAConnection d R) : MathlibExt.Analysis.Scattering.NonAbelianXRay3D.NAConnection d R :=
  ⟨C.A, C.Φ, C.smoothA, C.smoothΦ⟩

private def toExtGauge {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (g : NAGauge d R) : MathlibExt.Analysis.Scattering.NonAbelianXRay3D.NAGauge d R :=
  ⟨g.u, g.uInv, g.smoothU, g.smoothUInv, g.mul_inv, g.inv_mul⟩

private lemma hamFlowEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    hamFlowEps (metricHam G) hR t q =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG hR t q := by
  set hH := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG.smooth
  set hc := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG R
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField (metricHam G) hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow hH hR hc s q,
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_zero hH hR hc q,
      fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt hH hR hc q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_unique hH hR hc hspec.1 hspec.2 t

private lemma naTransportEps_eq {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R₀ : ℝ} (hR : 0 < R₀) (C : NAConnection d R) (q : Phase d) (t : ℝ) :
    naTransportEps G hR C q t =
      MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport hG hR (toExtConn C) q t := by
  have hflow : ∀ s, atten G C (hamFlowEps (metricHam G) hR s q) =
      MathlibExt.Analysis.Scattering.NonAbelianXRay3D.attenAlong hG hR (toExtConn C) q s := fun s => by
    rw [hamFlowEps_eq hG hR s q]
    rfl
  have hex : ∃ U : ℝ → R,
      U 0 = 1 ∧ ∀ s, HasDerivAt U (-(atten G C (hamFlowEps (metricHam G) hR s q)) * U s) s := by
    refine ⟨MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport hG hR (toExtConn C) q, ?_, fun s => ?_⟩
    · simp only [MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport,
        MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_zero]
    · rw [hflow s]
      exact MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_hasDerivAt hG hR (toExtConn C) q s
  have hspec := Classical.epsilon_spec hex
  set U := Classical.epsilon (fun U : ℝ → R =>
    U 0 = 1 ∧ ∀ s, HasDerivAt U (-(atten G C (hamFlowEps (metricHam G) hR s q)) * U s) s)
  set V := MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport hG hR (toExtConn C) q
  have hZ0 : (fun s => U s - V s) 0 = 0 := by
    simp only [hspec.1, V, MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport,
      MathlibExt.Analysis.ODE.LinearMatrixODE.peanoBaker_zero, sub_self]
  have hL : Continuous (fun s => -MathlibExt.Analysis.Scattering.NonAbelianXRay3D.attenAlong hG hR (toExtConn C) q s) :=
    (MathlibExt.Analysis.Scattering.NonAbelianXRay3D.continuous_attenAlong hG hR (toExtConn C) q).neg
  have hZd : ∀ s, HasDerivAt (fun τ => U τ - V τ)
      ((-MathlibExt.Analysis.Scattering.NonAbelianXRay3D.attenAlong hG hR (toExtConn C) q s) * (U s - V s) +
        (U s - V s) * (0 : R)) s := fun s => by
    have h1 := hspec.2 s
    rw [hflow s] at h1
    have h2 := MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_hasDerivAt hG hR (toExtConn C) q s
    convert h1.sub h2 using 1
    simp only [mul_zero, add_zero, mul_sub]
  have hzero := MathlibExt.Analysis.ODE.LinearMatrixODE.twoSidedLinearODE_eq_zero_univ hL continuous_const hZd hZ0 t
  exact sub_eq_zero.mp hzero

end Bridge

theorem nonabelian_smooth_curved_2d_gauge_equiv {m : ℕ} {L M_μ M_A M_Φ C_P : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * naSmoothMeffSq M_μ M_A M_Φ < 1) {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), gaussCurv2D μ (mk2 x y) ≤ 0)
    (hμ_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), Real.exp (-μ (mk2 x y)) ≤ M_μ)
    (hPoinc : ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L μ v ≤ C_P * smNormSq L μ (vfX μ v))
    {A₁₀ A₁₁ Φ₁ A₂₀ A₂₁ Φ₂ : R2 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun q => A₁₀ q i j)) (hA₁₁ : ∀ i j, Continuous (fun q => A₁₁ q i j))
    (hΦ₁ : ∀ i j, Continuous (fun q => Φ₁ q i j)) (hA₂₀ : ∀ i j, Continuous (fun q => A₂₀ q i j))
    (hA₂₁ : ∀ i j, Continuous (fun q => A₂₁ q i j)) (hΦ₂ : ∀ i j, Continuous (fun q => Φ₂ q i j))
    (hA₁_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₁₀ (mk2 x y)) + frobSq (A₁₁ (mk2 x y)) ≤ M_A ^ 2)
    (hA₂_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₂₀ (mk2 x y)) + frobSq (A₂₁ (mk2 x y)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), frobSq (Φ₁ (mk2 x y)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), frobSq (Φ₂ (mk2 x y)) ≤ M_Φ ^ 2)
    {U : R3 → MatR m} (hU : ∀ i j : Fin m, ContDiff ℝ 3 (fun p => U p i j))
    (hadm : IsMatPestovAdmissible L U)
    (hPDE : ∀ p : R3, matVfX μ U p =
      -(matConnEval2D μ A₁₀ A₁₁ Φ₁ p) * (1 + U p) + (1 + U p) * (matConnEval2D μ A₂₀ A₂₁ Φ₂ p)) :
    let g : R2 → MatR m := fun q => 1 + U (mk3 (q 0) (q 1) 0)
    (∀ i j : Fin m, ContDiff ℝ 3 (fun q : R2 => g q i j)) ∧
    (∀ y : ℝ, g (mk2 (L / 2) y) = 1 ∧ g (mk2 (-L / 2) y) = 1) ∧
    (∀ x : ℝ, g (mk2 x (L / 2)) = 1 ∧ g (mk2 x (-L / 2)) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      Matrix.of (fun i j => d2 0 (fun q => g q i j) (mk2 x y)) + A₁₀ (mk2 x y) * g (mk2 x y) =
        g (mk2 x y) * A₂₀ (mk2 x y) ∧
      Matrix.of (fun i j => d2 1 (fun q => g q i j) (mk2 x y)) + A₁₁ (mk2 x y) * g (mk2 x y) =
        g (mk2 x y) * A₂₁ (mk2 x y) ∧
      Φ₁ (mk2 x y) * g (mk2 x y) = g (mk2 x y) * Φ₂ (mk2 x y)) := by
  have hres :=
    MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_curved_2D_gaugeEquiv
      hL hMμ hMA hMΦ hsmall hμ (fun x y hx hy => hK x hx y hy) (fun x y hx hy => hμ_bd x hx y hy)
      hPoinc hA₁₀ hA₁₁ hΦ₁ hA₂₀ hA₂₁ hΦ₂
      (fun x y hx hy => hA₁_bd x hx y hy) (fun x y hx hy => hA₂_bd x hx y hy)
      (fun x y hx hy => hΦ₁_bd x hx y hy) (fun x y hx hy => hΦ₂_bd x hx y hy)
      hU hadm hPDE
  exact ⟨hres.1, hres.2.1, hres.2.2.1, fun x hx y hy => hres.2.2.2 x y hx hy⟩

theorem nonabelian_smooth_3d_cube_gauge_equiv {m : ℕ} {L M_μ M_A M_Φ C_P : ℝ} (hL : 0 < L)
    (hMμ : 0 ≤ M_μ) (hMA : 0 ≤ M_A) (hMΦ : 0 ≤ M_Φ)
    (hsmall : C_P * naSmoothMeffSq M_μ M_A M_Φ < 1)
    {A₁₀ A₁₁ A₁₂ Φ₁ A₂₀ A₂₁ A₂₂ Φ₂ : R3 → MatR m}
    (hA₁₀ : ∀ i j, Continuous (fun p => A₁₀ p i j)) (hA₁₁ : ∀ i j, Continuous (fun p => A₁₁ p i j))
    (hA₁₂ : ∀ i j, Continuous (fun p => A₁₂ p i j)) (hΦ₁ : ∀ i j, Continuous (fun p => Φ₁ p i j))
    (hA₂₀ : ∀ i j, Continuous (fun p => A₂₀ p i j)) (hA₂₁ : ∀ i j, Continuous (fun p => A₂₁ p i j))
    (hA₂₂ : ∀ i j, Continuous (fun p => A₂₂ p i j)) (hΦ₂ : ∀ i j, Continuous (fun p => Φ₂ p i j))
    (hA₁_xy : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₁₀ (mk3 x y z)) + frobSq (A₁₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_xy : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₂₀ (mk3 x y z)) + frobSq (A₂₁ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₁_yz : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₁₁ (mk3 x y z)) + frobSq (A₁₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hA₂_yz : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (A₂₁ (mk3 x y z)) + frobSq (A₂₂ (mk3 x y z)) ≤ M_A ^ 2)
    (hΦ₁_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (Φ₁ (mk3 x y z)) ≤ M_Φ ^ 2)
    (hΦ₂_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      frobSq (Φ₂ (mk3 x y z)) ≤ M_Φ ^ 2)
    {μz νx : ℝ → R2 → ℝ} (hμz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ContDiff ℝ 3 (μz z))
    (hνx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ContDiff ℝ 3 (νx x))
    (hKz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D (μz z) (mk2 x y) ≤ 0)
    (hKx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D (νx x) (mk2 y z) ≤ 0)
    (hμz_bd : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      Real.exp (-μz z (mk2 x y)) ≤ M_μ)
    (hνx_bd : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      Real.exp (-νx x (mk2 y z)) ≤ M_μ)
    (hPz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L (μz z) v ≤ C_P * smNormSq L (μz z) (vfX (μz z) v))
    (hPx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ v : R3 → ℝ, ContDiff ℝ 2 v → IsPestovAdmissible L v →
      smNormSq L (νx x) v ≤ C_P * smNormSq L (νx x) (vfX (νx x) v))
    {Uz Vx : ℝ → R3 → MatR m}
    (hUz : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ i j : Fin m, ContDiff ℝ 3 (fun p => Uz z p i j))
    (hVx : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ i j : Fin m, ContDiff ℝ 3 (fun p => Vx x p i j))
    (hadm_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), IsMatPestovAdmissible L (Uz z))
    (hadm_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), IsMatPestovAdmissible L (Vx x))
    (hPDE_z : ∀ z ∈ Set.Icc (-L / 2) (L / 2), ∀ p : R3,
      matVfX (μz z) (Uz z) p =
        -(matConnEval2D (μz z) (fun q => A₁₀ (mk3 (q 0) (q 1) z))
            (fun q => A₁₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₁ (mk3 (q 0) (q 1) z)) p) * (1 + Uz z p) +
          (1 + Uz z p) * (matConnEval2D (μz z) (fun q => A₂₀ (mk3 (q 0) (q 1) z))
            (fun q => A₂₁ (mk3 (q 0) (q 1) z)) (fun q => Φ₂ (mk3 (q 0) (q 1) z)) p))
    (hPDE_x : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ p : R3,
      matVfX (νx x) (Vx x) p =
        -(matConnEval2D (νx x) (fun q => A₁₁ (mk3 x (q 0) (q 1)))
            (fun q => A₁₂ (mk3 x (q 0) (q 1))) (fun q => Φ₁ (mk3 x (q 0) (q 1))) p) * (1 + Vx x p) +
          (1 + Vx x p) * (matConnEval2D (νx x) (fun q => A₂₁ (mk3 x (q 0) (q 1)))
            (fun q => A₂₂ (mk3 x (q 0) (q 1))) (fun q => Φ₂ (mk3 x (q 0) (q 1))) p)) :
    let g : R3 → MatR m := fun p => 1 + Uz (p 2) (mk3 (p 0) (p 1) 0)
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 x y z) = 1 + Vx x (mk3 y z 0)) ∧
    (∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 (L / 2) y z) = 1 ∧ g (mk3 (-L / 2) y z) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 x (L / 2) z) = 1 ∧ g (mk3 x (-L / 2) z) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      g (mk3 x y (L / 2)) = 1 ∧ g (mk3 x y (-L / 2)) = 1) ∧
    (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2), ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      Matrix.of (fun i j => deriv (fun t => g (mk3 t y z) i j) x) +
          A₁₀ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₀ (mk3 x y z) ∧
      Matrix.of (fun i j => deriv (fun t => g (mk3 x t z) i j) y) +
          A₁₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₁ (mk3 x y z) ∧
      Matrix.of (fun i j => derivWithin (fun t => g (mk3 x y t) i j) (Set.Icc (-L / 2) (L / 2)) z) +
          A₁₂ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * A₂₂ (mk3 x y z) ∧
      Φ₁ (mk3 x y z) * g (mk3 x y z) = g (mk3 x y z) * Φ₂ (mk3 x y z)) := by
  have hres :=
    MathlibExt.Analysis.Scattering.NonAbelianSmoothPestov3D.naSmooth_3D_cube_gaugeEquiv
      hL hMμ hMA hMΦ hsmall hA₁₀ hA₁₁ hA₁₂ hΦ₁ hA₂₀ hA₂₁ hA₂₂ hΦ₂
      (fun x y z hx hy hz => hA₁_xy x hx y hy z hz) (fun x y z hx hy hz => hA₂_xy x hx y hy z hz)
      (fun x y z hx hy hz => hA₁_yz x hx y hy z hz) (fun x y z hx hy hz => hA₂_yz x hx y hy z hz)
      (fun x y z hx hy hz => hΦ₁_bd x hx y hy z hz) (fun x y z hx hy hz => hΦ₂_bd x hx y hy z hz)
      hμz hνx (fun z hz x y hx hy => hKz z hz x hx y hy) (fun x hx y z hy hz => hKx x hx y hy z hz)
      (fun z hz x y hx hy => hμz_bd z hz x hx y hy) (fun x hx y z hy hz => hνx_bd x hx y hy z hz)
      hPz hPx hUz hVx hadm_z hadm_x hPDE_z hPDE_x
  exact ⟨fun x hx y hy z hz => hres.1 x y z hx hy hz,
    fun y hy z hz => hres.2.1 y z hy hz,
    fun x hx z hz => hres.2.2.1 x z hx hz,
    fun x hx y hy => hres.2.2.2.1 x y hx hy,
    fun x hx y hy z hz => hres.2.2.2.2 x y z hx hy hz⟩

theorem nonabelian_global_analytic_gauge_equiv_nd {d : ℕ} (hd : 2 ≤ d)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {e₀ : Ed d} (he₀ : ‖e₀‖ = 1) (C₁ C₂ : NAConnection d R) (g₁ g₂ : NAGauge d R)
    (hg₁_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₁.u y = 1) (hg₂_bd : ∀ y : Ed d, ⟪y, e₀⟫ = 0 → g₂.u y = 1)
    (hA₁n : ∀ x : Ed d, (gaugePullback g₁ C₁).A x e₀ = 0)
    (hA₂n : ∀ x : Ed d, (gaugePullback g₂ C₂).A x e₀ = 0)
    (hA_ana : ∀ y v : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ => ((gaugePullback g₁ C₁).A (y + r • e₀) - (gaugePullback g₂ C₂).A (y + r • e₀)) v) Set.univ)
    (hΦ_ana : ∀ y : Ed d, ⟪y, e₀⟫ = 0 →
      AnalyticOnNhd ℝ (fun r : ℝ => (gaugePullback g₁ C₁).Φ (y + r • e₀) - (gaugePullback g₂ C₂).Φ (y + r • e₀)) Set.univ)
    {W : Ed d → Ed d → R} (hW_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : Phase d => W p.1 p.2))
    (hPDE : ∀ x ξ : Ed d, ‖ξ‖ = 1 →
      fderiv ℝ (fun z => W z ξ) x ξ + (C₁.A x ξ + C₁.Φ x) * W x ξ - W x ξ * (C₂.A x ξ + C₂.Φ x) = 0)
    (hbd : ∀ y ξ : Ed d, ⟪y, e₀⟫ = 0 → ‖ξ‖ = 1 → W y ξ = 1) :
    let g := gaugeComp g₁ (gaugeInv g₂)
    (∀ y : Ed d, ⟪y, e₀⟫ = 0 → g.u y = 1) ∧
    (∀ x : Ed d, C₂.A x = (gaugePullback g C₁).A x ∧ C₂.Φ x = (gaugePullback g C₁).Φ x) :=
  MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.naFlatTransport_globalAnalytic_gaugeEquiv
    hd he₀ (toExtConn C₁) (toExtConn C₂) (toExtGauge g₁) (toExtGauge g₂)
    hg₁_bd hg₂_bd hA₁n hA₂n hA_ana hΦ_ana hW_smooth hPDE hbd

theorem nonabelian_su2_unitary_scattering_witness
    {G : Ed 3 → Ed 3 →L[ℝ] Ed 3} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀) :
    let C₁ := su2WitnessConn
    let C₂ := gaugePullback su2WitnessGauge su2WitnessConn
    (∃ v : Ed 3, C₁.A 0 v * C₁.Φ 0 ≠ C₁.Φ 0 * C₁.A 0 v) ∧
    C₂.Φ 0 ≠ C₁.Φ 0 ∧
    (∀ q : Phase 3, ∀ t : ℝ,
      star (naTransportEps G hR C₁ q t) * naTransportEps G hR C₁ q t = 1 ∧
      naTransportEps G hR C₁ q t * star (naTransportEps G hR C₁ q t) = 1) ∧
    (∀ q : Phase 3, metricHam G q ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) →
      ∀ T : ℝ, 0 ≤ T →
      (∀ s ∈ Set.Icc 0 T, ‖(hamFlowEps (metricHam G) hR s q).1‖ ≤ R₀) →
      ‖q.1‖ = 1 → ‖(hamFlowEps (metricHam G) hR T q).1‖ = 1 →
      naTransportEps G hR C₂ q T = naTransportEps G hR C₁ q T) := by
  letI : CompleteSpace Op4 := FiniteDimensional.completeSpace ℝ Op4
  let hG' := toExtCometric hG
  have hw := MathlibExt.Analysis.Scattering.NonAbelianXRay3D.nonAbelian_su2_witness hG' hR
  refine ⟨hw.1, hw.2.1, fun q t => ?_, fun q hq T hT hball hq1 hqT => ?_⟩
  · rw [naTransportEps_eq hG' hR su2WitnessConn q t]
    exact hw.2.2.1 q t
  · rw [naTransportEps_eq hG' hR (gaugePullback su2WitnessGauge su2WitnessConn) q T,
        naTransportEps_eq hG' hR su2WitnessConn q T]
    have hball' : ∀ s ∈ Set.Icc 0 T,
        ‖(MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG' hR s q).1‖ ≤ R₀ := by
      intro s hs; rw [← hamFlowEps_eq hG' hR s q]; exact hball s hs
    have hqT' : ‖(MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG' hR T q).1‖ = 1 := by
      rw [← hamFlowEps_eq hG' hR T q]; exact hqT
    exact hw.2.2.2 q hq T hT hball' hq1 hqT'

end NonAbelianXRay3DChallenge
end
