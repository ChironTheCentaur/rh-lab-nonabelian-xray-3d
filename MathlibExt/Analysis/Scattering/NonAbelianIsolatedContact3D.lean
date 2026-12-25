/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianXRay3D
public import MathlibExt.Analysis.Scattering.MetricExpDiffeo3D

/-!
# Exterior-Ball Isolated-Contact Theorem for the Non-Abelian X-Ray Transform on Simple Manifolds

This module proves the **Non-Abelian Isolated-Contact Theorem** (`naIsolatedContact_of_simple`)
for the non-Abelian X-ray transform (matrix connection `A` + Higgs field `Φ` over any complete
real normed algebra `R`, e.g. `GL(m, ℂ)` or `U(m)`) on an arbitrary **simple** Riemannian domain
`(U, g = G⁻¹)` of dimension `d ≥ 2` (in particular `d = 3`) **without any strictly convex
foliation hypothesis**.

## Mathematical context
Paternain–Salo–Uhlmann–Zhou (2019) proved injectivity of the non-Abelian X-ray transform in
dimension `d ≥ 3` under a strictly convex foliation hypothesis. In November 2026, Amar
(`arXiv:2611.39351`) and Lam (`arXiv:2611.39358`) constructed simple `d`-manifolds (`d ≥ 3`) that
admit no strictly convex foliation. Following the exterior-ball-in-geodesic-space strategy
pioneered for unattenuated tensor tomography by Paternain (`arXiv:2612.35865`, Dec 2026), this
module establishes the full non-Abelian geometric reduction on any simple domain `IsMetricSimpleOn`:

## Main results
* `fderiv_metricExp_radial`, `fderiv_metricExp_tangential`: exact radial and unit-sphere
  tangential differentials of `metricExp` in terms of `metricFlow`.
* `vertSubspace`, `vertSubspace_sup_eq_ker_ham`: **No-Conjugate Jacobi Transversality** — on any
  simple domain (`IsMetricSimpleOn`), for any two distinct times `t₁ ≠ t₂` along a unit-speed
  geodesic segment in `U`, the pulled-back vertical subspaces `E_{t₁}, E_{t₂}` and the flow line
  `ℝ ∙ flowVec` form an exact direct-sum decomposition of the `(2d - 1)`-dimensional energy-shell
  tangent space `ker (dH(q₀))`.
* `flowInvariant_nondegenerate_at_most_one_bad_time`: any smooth flow-invariant function `F` on
  geodesic space with nonvanishing differential on `ker (dH(q₀))` has a strictly negative
  fibre-sphere variation at every time along the geodesic except at most one vertically tangent
  contact time `t*`.
* `exists_open_cone_sublevel`: any strictly negative fibre-sphere variation produces a nonempty
  open spatial ball `B(p, δ)` and a nonempty open patch of directions on the unit `G`-sphere
  contained strictly in the exterior sublevel `{F < F(q₀)}`.
* `naIsolatedContact_of_simple`: **Non-Abelian Exterior-Ball Isolated-Contact Theorem** — combining
  Jacobi transversality with Rung 1's affine-fibre locking (`naRegular_locks_gauge`) and
  all-direction homogeneous Grönwall propagation (`naRegular_propagate_along_geodesic`), the set of
  non-locked contact times along a first-contact geodesic on a simple `d`-manifold (`d ≥ 2`) has
  **at most one point `t*`**, the transport quotient `W` equals the locked gauge `u` on both sides
  of `t*` (and at `t*` by continuity), and `t*` is vertically tangent (`E_{t*} ≤ ker dF`).
-/

set_option autoImplicit false

@[expose] public section

open Real Metric Set Filter Topology Function
open scoped RealInnerProductSpace NNReal Topology
open MathlibExt.Analysis.ODE.LinearMatrixODE
open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.NonAbelianXRay3D

namespace MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D

section FlowAndExpDiff

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

lemma differentiable_metricFlow (t : ℝ) : Differentiable ℝ (metricFlow hG hR t) := by
  have hc : ContDiff ℝ 1 (fun q : Phase d => metricFlow hG hR t q) :=
    (metricFlow_contDiff hG hR 1).comp (contDiff_id.prodMk contDiff_const)
  exact hc.differentiable (by simp)

lemma fderiv_metricFlow_comp (s t : ℝ) (q : Phase d) :
    (fderiv ℝ (metricFlow hG hR s) (metricFlow hG hR t q)).comp
      (fderiv ℝ (metricFlow hG hR t) q) = fderiv ℝ (metricFlow hG hR (s + t)) q := by
  have h1 := ((differentiable_metricFlow hG hR s (metricFlow hG hR t q)).hasFDerivAt.comp q
    (differentiable_metricFlow hG hR t q).hasFDerivAt).fderiv
  have hfun : (metricFlow hG hR s ∘ metricFlow hG hR t) = metricFlow hG hR (s + t) := by
    funext p; exact (metricFlow_add hG hR s t p).symm
  rw [hfun] at h1
  exact h1.symm

lemma fderiv_metricFlow_inv_comp (t : ℝ) (q : Phase d) :
    (fderiv ℝ (metricFlow hG hR (-t)) (metricFlow hG hR t q)).comp
      (fderiv ℝ (metricFlow hG hR t) q) = ContinuousLinearMap.id ℝ (Phase d) := by
  rw [fderiv_metricFlow_comp hG hR (-t) t q, neg_add_cancel]
  have hid : metricFlow hG hR 0 = id := funext (metricFlow_zero hG hR)
  rw [hid, fderiv_id]

lemma fderiv_metricFlow_comp_inv (t : ℝ) (q : Phase d) :
    (fderiv ℝ (metricFlow hG hR t) q).comp
      (fderiv ℝ (metricFlow hG hR (-t)) (metricFlow hG hR t q)) =
      ContinuousLinearMap.id ℝ (Phase d) := by
  have h := fderiv_metricFlow_comp hG hR t (-t) (metricFlow hG hR t q)
  have hback : metricFlow hG hR (-t) (metricFlow hG hR t q) = q := by
    rw [← metricFlow_add, neg_add_cancel, metricFlow_zero]
  rw [hback, add_neg_cancel] at h
  have hid : metricFlow hG hR 0 = id := funext (metricFlow_zero hG hR)
  rw [hid, fderiv_id] at h
  exact h

lemma fderiv_metricFlow_injective (t : ℝ) (q : Phase d) :
    Injective (fderiv ℝ (metricFlow hG hR t) q) := by
  intro a b hab
  have h := congrArg (fun z => fderiv ℝ (metricFlow hG hR (-t)) (metricFlow hG hR t q) z) hab
  have hl := congrArg (fun L : Phase d →L[ℝ] Phase d => L a) (fderiv_metricFlow_inv_comp hG hR t q)
  have hr := congrArg (fun L : Phase d →L[ℝ] Phase d => L b) (fderiv_metricFlow_inv_comp hG hR t q)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hl hr
  rw [hl, hr] at h
  exact h

/-- Tangent vector to the global cutoff flow `s ↦ metricFlow hG hR s q` at `s = 0`. -/
noncomputable def flowVec {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (_hG : IsCometric G)
    {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  hamCutoffField (metricHam G) hR q

lemma metricFlow_hasDerivAt_cutoff (q : Phase d) (t : ℝ) :
    HasDerivAt (fun s => metricFlow hG hR s q)
      (hamCutoffField (metricHam G) hR (metricFlow hG hR t q)) t :=
  hamFlow_hasDerivAt (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) q t

lemma metricFlow_hasDerivAt_field {q : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (ht : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    HasDerivAt (fun s => metricFlow hG hR s q)
      (hamField (metricHam G) (metricFlow hG hR t q)) t :=
  hamFlow_hasDerivAt_field (contDiff_metricHam hG.smooth) hR (isCoerciveOn_metricHam hG R) hq ht

/-- The flow differential pushes `flowVec q` forward to `hamField (metricHam G) (φ_t q)` at every
time `t` where the trajectory is on the energy band inside `closedBall 0 R`. -/
lemma fderiv_metricFlow_flowVec {q : Phase d}
    (hq : metricHam G q ∈ Icc (3 / 8 : ℝ) (5 / 8)) {t : ℝ}
    (htball : ‖(metricFlow hG hR t q).1‖ ≤ R) :
    fderiv ℝ (metricFlow hG hR t) q (flowVec hG hR q) =
      hamField (metricHam G) (metricFlow hG hR t q) := by
  have hd0 : HasDerivAt (fun s => metricFlow hG hR s q) (flowVec hG hR q) 0 := by
    have h := metricFlow_hasDerivAt_cutoff hG hR q 0
    rwa [metricFlow_zero] at h
  have hcomp : HasDerivAt (fun s => metricFlow hG hR t (metricFlow hG hR s q))
      (fderiv ℝ (metricFlow hG hR t) q (flowVec hG hR q)) 0 := by
    have hfd : HasFDerivAt (metricFlow hG hR t) (fderiv ℝ (metricFlow hG hR t) q)
        (metricFlow hG hR 0 q) := by
      rw [metricFlow_zero]; exact (differentiable_metricFlow hG hR t q).hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hd0
  have hshift : (fun s => metricFlow hG hR t (metricFlow hG hR s q)) =
      fun s => metricFlow hG hR (t + s) q := by
    funext s; exact (metricFlow_add hG hR t s q).symm
  have hdt : HasDerivAt (fun s => metricFlow hG hR (t + s) q)
      (hamField (metricHam G) (metricFlow hG hR t q)) 0 := by
    have h1 := metricFlow_hasDerivAt_field hG hR hq htball
    have hadd : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h2 : HasDerivAt (fun s => metricFlow hG hR (t + s) q)
        ((1 : ℝ) • hamField (metricHam G) (metricFlow hG hR (t + 0) q)) 0 :=
      (by simpa [add_zero] using h1 :
        HasDerivAt (fun r => metricFlow hG hR r q) _ (t + 0)).scomp (0 : ℝ) hadd
    simpa only [add_zero, one_smul] using h2
  rw [hshift] at hcomp
  exact hcomp.unique hdt

/-- **Radial derivative of `metricExp`:** along a unit-speed geodesic `t ↦ (metricFlow t (p, ξ)).1`,
`D(exp_p)(T • ξ)(ξ) = G(x(T)) ξ(T)`. -/
theorem fderiv_metricExp_radial {p ξ : Ed d} (hξ : ⟪ξ, G p ξ⟫ = 1) {T : ℝ} (hT : 0 < T)
    (hTball : ‖(metricFlow hG hR T (p, ξ)).1‖ ≤ R) :
    fderiv ℝ (metricExp hG hR p) (T • ξ) ξ =
      G (metricFlow hG hR T (p, ξ)).1 (metricFlow hG hR T (p, ξ)).2 := by
  have hξne : ξ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hξ; norm_num at hξ
  have hTξne : T • ξ ≠ 0 := smul_ne_zero hT.ne' hξne
  have hN1 : metricNorm G p ξ = 1 := by simp [metricNorm, hξ]
  have hDir : metricDir G p ξ = ξ := by simp [metricDir, hN1]
  have hdiff : DifferentiableAt ℝ (metricExp hG hR p) (T • ξ) :=
    (contDiffAt_metricExp hG hR p hTξne 1).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => (T + s) • ξ) ξ 0 := by
    have hadd : HasDerivAt (fun s : ℝ => T + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add T
    simpa only [one_smul] using hadd.smul_const ξ
  have h1 : HasDerivAt (fun s : ℝ => metricExp hG hR p ((T + s) • ξ))
      (fderiv ℝ (metricExp hG hR p) (T • ξ) ξ) 0 := by
    have hfd : HasFDerivAt (metricExp hG hR p) (fderiv ℝ (metricExp hG hR p) (T • ξ))
        ((T + (0 : ℝ)) • ξ) := by simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  have hev : (fun s : ℝ => metricExp hG hR p ((T + s) • ξ)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => (metricFlow hG hR (T + s) (p, ξ)).1 := by
    have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < T + s := by
      have hc : Continuous (fun s : ℝ => T + s) := continuous_const.add continuous_id
      have h0 : (0 : ℝ) < T + 0 := by simpa using hT
      exact (hc.continuousAt (x := 0)).eventually (lt_mem_nhds h0)
    filter_upwards [hpos] with s hs
    rw [metricExp_smul hG hR p ξ hs, hN1, mul_one, hDir]
  have hqBand : metricHam G (p, ξ) ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    simp only [metricHam, hξ]; constructor <;> norm_num
  have hvel := metricFlow_velocity hG hR hqBand hTball
  have h2 : HasDerivAt (fun s : ℝ => (metricFlow hG hR (T + s) (p, ξ)).1)
      (G (metricFlow hG hR T (p, ξ)).1 (metricFlow hG hR T (p, ξ)).2) 0 := by
    have hadd : HasDerivAt (fun s : ℝ => T + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add T
    have hc : HasDerivAt (fun s => (metricFlow hG hR (T + s) (p, ξ)).1)
        ((1 : ℝ) • G (metricFlow hG hR (T + 0) (p, ξ)).1 (metricFlow hG hR (T + 0) (p, ξ)).2) 0 :=
      (by simpa [add_zero] using hvel :
        HasDerivAt (fun r => (metricFlow hG hR r (p, ξ)).1) _ (T + 0)).scomp (0 : ℝ) hadd
    simpa only [add_zero, one_smul] using hc
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

/-- **Tangential derivative of `metricExp`:** for any covector variation `w` tangent to the unit
`G(p)`-sphere (`⟪w, G p ξ⟫ = 0`),
`D(exp_p)(T • ξ)(T • w) = (D(metricFlow T)(p, ξ)(0, w)).1`. -/
theorem fderiv_metricExp_tangential {p ξ : Ed d} (hξ : ⟪ξ, G p ξ⟫ = 1) {T : ℝ} (hT : 0 < T)
    {w : Ed d} (hw : ⟪w, G p ξ⟫ = 0) :
    fderiv ℝ (metricExp hG hR p) (T • ξ) (T • w) =
      (fderiv ℝ (metricFlow hG hR T) (p, ξ) (0, w)).1 := by
  by_cases hw0 : w = 0
  · simp [hw0, show ((0 : Ed d), (0 : Ed d)) = 0 from rfl]
  have hξne : ξ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hξ; norm_num at hξ
  have hTξne : T • ξ ≠ 0 := smul_ne_zero hT.ne' hξne
  have hpos : 0 < ⟪w, G p w⟫ := hG.pos p w hw0
  set N : ℝ := Real.sqrt ⟪w, G p w⟫
  have hN : 0 < N := Real.sqrt_pos.2 hpos
  set u : Ed d := N⁻¹ • w
  have hu_norm : ⟪u, G p u⟫ = 1 := by
    simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
    have hsq : N ^ 2 = ⟪w, G p w⟫ := Real.sq_sqrt hpos.le
    have hNne : N ≠ 0 := hN.ne'
    calc N⁻¹ * (N⁻¹ * ⟪w, G p w⟫) = (N⁻¹ * N⁻¹) * N ^ 2 := by rw [hsq]; ring
      _ = 1 := by field_simp [hNne]
  have hu_orth : ⟪u, G p ξ⟫ = 0 := by simp [u, real_inner_smul_left, hw]
  have hu_orth' : ⟪ξ, G p u⟫ = 0 := by rw [← hG.symm, real_inner_comm]; exact hu_orth
  set γ : ℝ → Ed d := fun s => Real.cos s • ξ + Real.sin s • u
  have hγ_sphere : ∀ s, ⟪γ s, G p (γ s)⟫ = 1 := fun s => by
    simp only [γ, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hξ, hu_norm, hu_orth, hu_orth']
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hγ_eq : ∀ s, metricExp hG hR p (T • γ s) = (metricFlow hG hR T (p, γ s)).1 := fun s => by
    have hNs : metricNorm G p (γ s) = 1 := by simp [metricNorm, hγ_sphere s]
    have hDs : metricDir G p (γ s) = γ s := by simp [metricDir, hNs]
    rw [metricExp_smul hG hR p (γ s) hT, hNs, mul_one, hDs]
  have hγd : HasDerivAt γ u 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const ξ
    have h2 := (Real.hasDerivAt_sin 0).smul_const u
    have h3 := h1.fun_add h2
    simpa only [γ, Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] using h3
  have hdiffExp : DifferentiableAt ℝ (metricExp hG hR p) (T • ξ) :=
    (contDiffAt_metricExp hG hR p hTξne 1).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s => metricExp hG hR p (T • γ s))
      (fderiv ℝ (metricExp hG hR p) (T • ξ) (T • u)) 0 := by
    have hfd : HasFDerivAt (metricExp hG hR p) (fderiv ℝ (metricExp hG hR p) (T • ξ))
        (T • γ 0) := by simpa [γ] using hdiffExp.hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) (hγd.const_smul T)
  have h2 : HasDerivAt (fun s => (metricFlow hG hR T (p, γ s)).1)
      ((fderiv ℝ (metricFlow hG hR T) (p, ξ) (0, u)).1) 0 := by
    have hpair : HasDerivAt (fun s => (p, γ s)) ((0 : Ed d), u) 0 :=
      (hasDerivAt_const (0 : ℝ) p).prodMk hγd
    have hfd : HasFDerivAt (metricFlow hG hR T) (fderiv ℝ (metricFlow hG hR T) (p, ξ))
        (p, γ 0) := by simpa [γ] using (differentiable_metricFlow hG hR T (p, ξ)).hasFDerivAt
    have hflow := hfd.comp_hasDerivAt (0 : ℝ) hpair
    exact (ContinuousLinearMap.fst ℝ (Ed d) (Ed d)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hflow
  have heq_u : fderiv ℝ (metricExp hG hR p) (T • ξ) (T • u) =
      (fderiv ℝ (metricFlow hG hR T) (p, ξ) (0, u)).1 := by
    have hfun : (fun s => metricExp hG hR p (T • γ s)) =
        fun s => (metricFlow hG hR T (p, γ s)).1 := funext hγ_eq
    rw [hfun] at h1
    exact h1.unique h2
  have hw_eq : w = N • u := by simp [u, smul_smul, hN.ne']
  calc fderiv ℝ (metricExp hG hR p) (T • ξ) (T • w)
      = N • fderiv ℝ (metricExp hG hR p) (T • ξ) (T • u) := by
        rw [hw_eq, smul_comm T N u, map_smul]
    _ = N • (fderiv ℝ (metricFlow hG hR T) (p, ξ) (0, u)).1 := by rw [heq_u]
    _ = (fderiv ℝ (metricFlow hG hR T) (p, ξ) (0, w)).1 := by
        rw [hw_eq, show ((0 : Ed d), N • u) = N • ((0 : Ed d), u) by ext <;> simp, map_smul]
        rfl

end FlowAndExpDiff

/-! ## Section 2: Vertical Jacobi subspaces & no-conjugate transversality on simple domains -/

section JacobiTransversality

variable {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R : ℝ} (hR : 0 < R)

/-- The **pulled-back unit-sphere vertical subspace** at time `t` along the geodesic through `q₀`:
variations in `T_{q₀}(Phase d)` that keep the base point `(φ_t q₀).1` fixed and stay tangent to
the unit cosphere `{⟪ξ, G x ξ⟫ = 1}` at time `t`. -/
noncomputable def vertSubspace (q₀ : Phase d) (t : ℝ) : Submodule ℝ (Phase d) :=
  Submodule.map (fderiv ℝ (metricFlow hG hR (-t)) (metricFlow hG hR t q₀)).toLinearMap
    (Submodule.prod (⊥ : Submodule ℝ (Ed d))
      ((ℝ ∙ G (metricFlow hG hR t q₀).1 (metricFlow hG hR t q₀).2)ᗮ))

lemma mem_vertSubspace_iff (q₀ : Phase d) (t : ℝ) (z : Phase d) :
    z ∈ vertSubspace hG hR q₀ t ↔
      (fderiv ℝ (metricFlow hG hR t) q₀ z).1 = 0 ∧
        ⟪(fderiv ℝ (metricFlow hG hR t) q₀ z).2,
          G (metricFlow hG hR t q₀).1 (metricFlow hG hR t q₀).2⟫ = 0 := by
  set qt := metricFlow hG hR t q₀
  set Lf := fderiv ℝ (metricFlow hG hR t) q₀
  set Lb := fderiv ℝ (metricFlow hG hR (-t)) qt
  have hbf : ∀ v, Lb (Lf v) = v := fun v => by
    have h := congrArg (fun M : Phase d →L[ℝ] Phase d => M v)
      (fderiv_metricFlow_inv_comp hG hR t q₀)
    simpa [Lb, Lf] using h
  have hfb : ∀ v, Lf (Lb v) = v := fun v => by
    have h := congrArg (fun M : Phase d →L[ℝ] Phase d => M v)
      (fderiv_metricFlow_comp_inv hG hR t q₀)
    simpa [Lb, Lf] using h
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at ha
    have hmem : ⟪G qt.1 qt.2, b⟫ = 0 :=
      (Submodule.mem_orthogonal (ℝ ∙ G qt.1 qt.2) b).mp hb (G qt.1 qt.2)
        (Submodule.mem_span_singleton_self _)
    have heq : Lf (Lb (a, b)) = (a, b) := hfb (a, b)
    change (Lf (Lb (a, b))).1 = 0 ∧ ⟪(Lf (Lb (a, b))).2, G qt.1 qt.2⟫ = 0
    rw [heq, ha, real_inner_comm]
    exact ⟨rfl, hmem⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Lf z, ⟨?_, ?_⟩, hbf z⟩
    · simp [h1]
    · rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro v hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      rw [real_inner_smul_left, real_inner_comm, h2, mul_zero]

lemma finrank_vertSubspace (hd : 1 ≤ d) {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2) (t : ℝ) :
    Module.finrank ℝ (vertSubspace hG hR q₀ t) = d - 1 := by
  set qt := metricFlow hG hR t q₀
  have hqt_unit : ⟪qt.2, G qt.1 qt.2⟫ = 1 := by
    have hm := metricFlow_ham hG hR q₀ t
    rw [hq₀] at hm
    unfold metricHam at hm
    linarith
  have hGne : G qt.1 qt.2 ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hqt_unit; norm_num at hqt_unit
  have hLb_inj : Injective (fderiv ℝ (metricFlow hG hR (-t)) qt).toLinearMap :=
    fderiv_metricFlow_injective hG hR (-t) qt
  unfold vertSubspace
  rw [← (Submodule.equivMapOfInjective _ hLb_inj _).finrank_eq]
  have heqv : ↥((⊥ : Submodule ℝ (Ed d)).prod (ℝ ∙ G qt.1 qt.2)ᗮ) ≃ₗ[ℝ]
      ↥(ℝ ∙ G qt.1 qt.2)ᗮ :=
    { toFun := fun v => ⟨v.1.2, v.2.2⟩
      invFun := fun w => ⟨(0, w.1), ⟨rfl, w.2⟩⟩
      left_inv := fun ⟨⟨a, _⟩, ha, _⟩ =>
        Subtype.ext (Prod.ext ((Submodule.mem_bot ℝ).mp ha).symm rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [heqv.finrank_eq]
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ G qt.1 qt.2)
  have hspan : Module.finrank ℝ (ℝ ∙ G qt.1 qt.2) = 1 := finrank_span_singleton hGne
  have hdim : Module.finrank ℝ (Ed d) = d := by simp [Ed]
  omega

lemma vertSubspace_le_ker_fderiv_ham (q₀ : Phase d) (t : ℝ) :
    vertSubspace hG hR q₀ t ≤ LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap := by
  intro z hz
  rw [mem_vertSubspace_iff] at hz
  rw [LinearMap.mem_ker]
  have hcomp : fderiv ℝ (metricHam G) q₀ z =
      fderiv ℝ (metricHam G) (metricFlow hG hR t q₀) (fderiv ℝ (metricFlow hG hR t) q₀ z) := by
    have hHdiff := (contDiff_metricHam hG.smooth).differentiable (by simp)
    have hd := ((hHdiff (metricFlow hG hR t q₀)).hasFDerivAt.comp q₀
      (differentiable_metricFlow hG hR t q₀).hasFDerivAt).fderiv
    have hfun : (metricHam G ∘ metricFlow hG hR t) = metricHam G := by
      funext p; exact metricFlow_ham hG hR p t
    rw [hfun] at hd
    exact congrArg (fun L : Phase d →L[ℝ] ℝ => L z) hd
  change fderiv ℝ (metricHam G) q₀ z = 0
  rw [hcomp]
  set v := fderiv ℝ (metricFlow hG hR t) q₀ z
  have hv_eq : v = ((0 : Ed d), v.2) := Prod.ext hz.1 rfl
  rw [hv_eq, ← inner_momGrad, momGrad_metricHam hG, real_inner_comm]
  exact hz.2

lemma flowVec_mem_ker_fderiv_ham (q₀ : Phase d) :
    flowVec hG hR q₀ ∈ LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap := by
  rw [LinearMap.mem_ker]
  have hd0 : HasDerivAt (fun s => metricFlow hG hR s q₀) (flowVec hG hR q₀) 0 := by
    have h := metricFlow_hasDerivAt_cutoff hG hR q₀ 0
    rwa [metricFlow_zero] at h
  have hHdiff : HasFDerivAt (metricHam G) (fderiv ℝ (metricHam G) q₀) (metricFlow hG hR 0 q₀) := by
    rw [metricFlow_zero]
    exact ((contDiff_metricHam hG.smooth).differentiable (by simp) q₀).hasFDerivAt
  have hcomp : HasDerivAt (fun s => metricHam G (metricFlow hG hR s q₀))
      (fderiv ℝ (metricHam G) q₀ (flowVec hG hR q₀)) 0 :=
    hHdiff.comp_hasDerivAt (0 : ℝ) hd0
  have hconst : (fun s => metricHam G (metricFlow hG hR s q₀)) = fun _ => metricHam G q₀ := by
    funext s; exact metricFlow_ham hG hR q₀ s
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (metricHam G q₀))

include hG in
lemma finrank_ker_fderiv_ham (hd : 1 ≤ d) {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap) = 2 * d - 1 := by
  have hunit : ⟪q₀.2, G q₀.1 q₀.2⟫ = 1 := by
    unfold metricHam at hq₀; linarith
  have hne : fderiv ℝ (metricHam G) q₀ (0, q₀.2) ≠ 0 := by
    rw [← inner_momGrad, momGrad_metricHam hG, real_inner_comm, hunit]
    norm_num
  have hsurj : Surjective (fderiv ℝ (metricHam G) q₀).toLinearMap := by
    intro r
    refine ⟨(r / fderiv ℝ (metricHam G) q₀ (0, q₀.2)) • ((0 : Ed d), q₀.2), ?_⟩
    change fderiv ℝ (metricHam G) q₀
      ((r / fderiv ℝ (metricHam G) q₀ (0, q₀.2)) • ((0 : Ed d), q₀.2)) = r
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ r hne
  have hrange : Module.finrank ℝ (LinearMap.range (fderiv ℝ (metricHam G) q₀).toLinearMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (metricHam G) q₀).toLinearMap
  have hdim : Module.finrank ℝ (Phase d) = 2 * d := by
    simp [Phase, Ed, Module.finrank_prod]
    ring
  omega

/-- **Core No-Conjugate Independence on Simple Manifolds (`t₁ < t₂`):**
If `z₁ ∈ E_{t₁}`, `z₂ ∈ E_{t₂}`, and `z₁ = z₂ + c • flowVec q₀` along a geodesic chord in a simple
domain `U`, then `z₁ = 0`, `z₂ = 0`, and `c = 0`. -/
lemma vertSubspace_eq_zero_of_lt {U : Set (Ed d)} (hSimple : IsMetricSimpleOn hG hR U)
    {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2)
    {a b : ℝ} (hγU : ∀ s ∈ Icc a b, (metricFlow hG hR s q₀).1 ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hlt : t₁ < t₂)
    {z₁ z₂ : Phase d} (hz₁ : z₁ ∈ vertSubspace hG hR q₀ t₁) (hz₂ : z₂ ∈ vertSubspace hG hR q₀ t₂)
    {c : ℝ} (heq : z₁ = z₂ + c • flowVec hG hR q₀) :
    z₁ = 0 ∧ z₂ = 0 ∧ c = 0 := by
  set T : ℝ := t₂ - t₁
  have hT : 0 < T := sub_pos.mpr hlt
  set q₁ := metricFlow hG hR t₁ q₀
  set q₂ := metricFlow hG hR t₂ q₀
  have hq₁H : metricHam G q₁ = 1 / 2 := by rw [metricFlow_ham, hq₀]
  have hq₀Band : metricHam G q₀ ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [hq₀]; constructor <;> norm_num
  have hq₁_unit : ⟪q₁.2, G q₁.1 q₁.2⟫ = 1 := by unfold metricHam at hq₁H; linarith
  have hq₁_ne : q₁.2 ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hq₁_unit; norm_num at hq₁_unit
  have hq₂_eq : metricFlow hG hR T q₁ = q₂ := by
    simp only [q₁, q₂, T, ← metricFlow_add, sub_add_cancel]
  have hq₂_ball : ‖q₂.1‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hSimple.subset_ball (hγU t₂ ht₂)
  -- `T • q₁.2` lies in `metricPolarDomain hG hR q₁.1 U`:
  have hmem_polar : T • q₁.2 ∈ metricPolarDomain hG hR q₁.1 U := by
    refine ⟨smul_ne_zero hT.ne' hq₁_ne, fun s hs => ?_⟩
    have hNs : metricNorm G q₁.1 q₁.2 = 1 := by simp [metricNorm, hq₁_unit]
    have hDs : metricDir G q₁.1 q₁.2 = q₁.2 := by simp [metricDir, hNs]
    rw [smul_smul, metricExp_smul hG hR q₁.1 q₁.2 (mul_pos hs.1 hT), hNs, mul_one, hDs]
    have hflow : metricFlow hG hR (s * T) q₁ = metricFlow hG hR (s * T + t₁) q₀ := by
      simp only [q₁, ← metricFlow_add]
    rw [show (q₁.1, q₁.2) = q₁ from rfl, hflow]
    refine hγU (s * T + t₁) ⟨?_, ?_⟩
    · nlinarith [ht₁.1, hs.1, hT]
    · nlinarith [ht₂.2, hs.2, hT]
  -- Apply `dφ_{t₂}` to `z₁ = z₂ + c • flowVec q₀` and inspect the `.1` component:
  rw [mem_vertSubspace_iff] at hz₁ hz₂
  set w₁ : Ed d := (fderiv ℝ (metricFlow hG hR t₁) q₀ z₁).2
  have hdφ₁ : fderiv ℝ (metricFlow hG hR t₁) q₀ z₁ = ((0 : Ed d), w₁) := Prod.ext hz₁.1 rfl
  have hdφ₂_z₁ : (fderiv ℝ (metricFlow hG hR t₂) q₀ z₁).1 =
      fderiv ℝ (metricExp hG hR q₁.1) (T • q₁.2) (T • w₁) := by
    have hcomp := congrArg (fun L : Phase d →L[ℝ] Phase d => (L z₁).1)
      (fderiv_metricFlow_comp hG hR T t₁ q₀)
    simp only [ContinuousLinearMap.comp_apply, T, sub_add_cancel] at hcomp
    rw [← hcomp, hdφ₁]
    exact (fderiv_metricExp_tangential hG hR hq₁_unit hT hz₁.2).symm
  have hdφ₂_rhs : (fderiv ℝ (metricFlow hG hR t₂) q₀ z₁).1 = c • G q₂.1 q₂.2 := by
    rw [heq, map_add, map_smul, Prod.fst_add, Prod.smul_fst, hz₂.1, zero_add,
      fderiv_metricFlow_flowVec hG hR hq₀Band hq₂_ball]
    simp only [hamField, momGrad_metricHam hG]
    rfl
  have hrad : fderiv ℝ (metricExp hG hR q₁.1) (T • q₁.2) q₁.2 = G q₂.1 q₂.2 := by
    have hTball' : ‖(metricFlow hG hR T (q₁.1, q₁.2)).1‖ ≤ R := by
      simpa [show (q₁.1, q₁.2) = q₁ from rfl, hq₂_eq] using hq₂_ball
    simpa [show (q₁.1, q₁.2) = q₁ from rfl, hq₂_eq] using
      fderiv_metricExp_radial hG hR hq₁_unit hT hTball'
  have hker : fderiv ℝ (metricExp hG hR q₁.1) (T • q₁.2) (T • w₁ - c • q₁.2) = 0 := by
    rw [map_sub, ← hdφ₂_z₁, hdφ₂_rhs, map_smul, hrad, sub_self]
  have hsurj := hSimple.surj q₁.1 (hγU t₁ ht₁) (T • q₁.2) hmem_polar
  have hinj : Injective (fderiv ℝ (metricExp hG hR q₁.1) (T • q₁.2)) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hcomb : T • w₁ - c • q₁.2 = 0 := hinj (by simpa using hker)
  have hc0 : c = 0 := by
    have hz₁2 : ⟪w₁, G q₁.1 q₁.2⟫ = 0 := hz₁.2
    have hinner := congrArg (fun v => ⟪v, G q₁.1 q₁.2⟫) hcomb
    simp only [inner_sub_left, real_inner_smul_left, inner_zero_left, hz₁2, hq₁_unit,
      mul_zero, mul_one, zero_sub, neg_eq_zero] at hinner
    exact hinner
  have hw₁0 : w₁ = 0 := by
    rw [hc0, zero_smul, sub_zero] at hcomb
    exact (smul_eq_zero.mp hcomb).resolve_left hT.ne'
  have hz₁0 : z₁ = 0 := by
    apply fderiv_metricFlow_injective hG hR t₁ q₀
    rw [hdφ₁, hw₁0, map_zero]
    rfl
  have hz₂0 : z₂ = 0 := by
    rw [hz₁0, hc0, zero_smul, add_zero] at heq
    exact heq.symm
  exact ⟨hz₁0, hz₂0, hc0⟩

/-- **Symmetric No-Conjugate Independence:** for any distinct times `t₁ ≠ t₂` in `[a, b]` along a
geodesic chord in a simple domain `U`, `z₁ + z₂ + c • flowVec q₀ = 0` with `zᵢ ∈ E_{tᵢ}` forces
`z₁ = 0`, `z₂ = 0`, and `c = 0`. -/
lemma vertSubspace_independent_of_simple {U : Set (Ed d)} (hSimple : IsMetricSimpleOn hG hR U)
    {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2)
    {a b : ℝ} (hγU : ∀ s ∈ Icc a b, (metricFlow hG hR s q₀).1 ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂)
    {z₁ z₂ : Phase d} (hz₁ : z₁ ∈ vertSubspace hG hR q₀ t₁) (hz₂ : z₂ ∈ vertSubspace hG hR q₀ t₂)
    {c : ℝ} (hsum : z₁ + z₂ + c • flowVec hG hR q₀ = 0) :
    z₁ = 0 ∧ z₂ = 0 ∧ c = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : z₁ = -z₂ + (-c) • flowVec hG hR q₀ := by
      have h2 : z₁ = -(z₂ + c • flowVec hG hR q₀) := by
        rw [← sub_eq_zero]; convert hsum using 1; abel
      rw [h2, neg_add, neg_smul]
    obtain ⟨h1, h2, h3⟩ := vertSubspace_eq_zero_of_lt hG hR hSimple hq₀ hγU ht₁ ht₂ hlt
      hz₁ (Submodule.neg_mem _ hz₂) heq
    exact ⟨h1, neg_eq_zero.mp h2, neg_eq_zero.mp h3⟩
  · have heq : z₂ = -z₁ + (-c) • flowVec hG hR q₀ := by
      have h2 : z₂ = -(z₁ + c • flowVec hG hR q₀) := by
        rw [← sub_eq_zero]; convert hsum using 1; abel
      rw [h2, neg_add, neg_smul]
    obtain ⟨h2, h1, h3⟩ := vertSubspace_eq_zero_of_lt hG hR hSimple hq₀ hγU ht₂ ht₁ hgt
      hz₂ (Submodule.neg_mem _ hz₁) heq
    exact ⟨neg_eq_zero.mp h1, h2, neg_eq_zero.mp h3⟩

/-- **No-Conjugate Jacobi Transversality on Simple Manifolds (NO Convex Foliation!):**
For any simple `d`-dimensional domain `U` (`1 ≤ d`) and any two distinct times `t₁ ≠ t₂` along a
unit-speed geodesic segment `γ([a, b]) ⊆ U`, the pulled-back vertical subspaces `E_{t₁}, E_{t₂}`
and the flow line `ℝ ∙ flowVec q₀` span the ENTIRE `(2d - 1)`-dimensional energy-shell tangent
space `ker (dH(q₀))` as a direct sum. -/
theorem vertSubspace_sup_eq_ker_ham (hd : 1 ≤ d)
    {U : Set (Ed d)} (hSimple : IsMetricSimpleOn hG hR U)
    {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2)
    {a b : ℝ} (hγU : ∀ s ∈ Icc a b, (metricFlow hG hR s q₀).1 ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂) :
    vertSubspace hG hR q₀ t₁ ⊔ vertSubspace hG hR q₀ t₂ ⊔ (ℝ ∙ flowVec hG hR q₀) =
      LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap := by
  set E₁ : Submodule ℝ (Phase d) := vertSubspace hG hR q₀ t₁
  set E₂ : Submodule ℝ (Phase d) := vertSubspace hG hR q₀ t₂
  set L : Submodule ℝ (Phase d) := ℝ ∙ flowVec hG hR q₀
  set K : Submodule ℝ (Phase d) := LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap
  have hle : E₁ ⊔ E₂ ⊔ L ≤ K := by
    refine sup_le (sup_le (vertSubspace_le_ker_fderiv_ham hG hR q₀ t₁)
      (vertSubspace_le_ker_fderiv_ham hG hR q₀ t₂)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact flowVec_mem_ker_fderiv_ham hG hR q₀
  have hflow_ne : flowVec hG hR q₀ ≠ 0 := by
    intro h0
    have hq₀Band : metricHam G q₀ ∈ Icc (3 / 8 : ℝ) (5 / 8) := by
      rw [hq₀]; constructor <;> norm_num
    have h1ball : ‖(metricFlow hG hR t₁ q₀).1‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hSimple.subset_ball (hγU t₁ ht₁)
    have hf := fderiv_metricFlow_flowVec hG hR hq₀Band h1ball
    rw [h0, map_zero] at hf
    have hvel0 : G (metricFlow hG hR t₁ q₀).1 (metricFlow hG hR t₁ q₀).2 = 0 := by
      have hfst := congrArg Prod.fst hf.symm
      simpa [hamField, momGrad_metricHam hG] using hfst
    have hunit : ⟪(metricFlow hG hR t₁ q₀).2,
        G (metricFlow hG hR t₁ q₀).1 (metricFlow hG hR t₁ q₀).2⟫ = 1 := by
      have hm := metricFlow_ham hG hR q₀ t₁
      rw [hq₀] at hm; unfold metricHam at hm; linarith
    rw [hvel0, inner_zero_right] at hunit
    norm_num at hunit
  have hinf12 : E₁ ⊓ E₂ = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz₁, hz₂⟩
    have hsum : z + (-z) + (0 : ℝ) • flowVec hG hR q₀ = 0 := by simp
    exact (vertSubspace_independent_of_simple hG hR hSimple hq₀ hγU ht₁ ht₂ hne
      hz₁ (Submodule.neg_mem _ hz₂) hsum).1
  have hinf12L : (E₁ ⊔ E₂) ⊓ L = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz12, hzL⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hz12
    rcases hz12 with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzL
    rcases hzL with ⟨c, hc⟩
    have hsum : z₁ + z₂ + (-c) • flowVec hG hR q₀ = 0 := by
      rw [neg_smul, hc, add_neg_cancel]
    obtain ⟨h1, h2, _⟩ := vertSubspace_independent_of_simple hG hR hSimple hq₀ hγU ht₁ ht₂ hne
      hz₁ hz₂ hsum
    simp [h1, h2]
  have hr1 : Module.finrank ℝ E₁ = d - 1 := finrank_vertSubspace hG hR hd hq₀ t₁
  have hr2 : Module.finrank ℝ E₂ = d - 1 := finrank_vertSubspace hG hR hd hq₀ t₂
  have hrL : Module.finrank ℝ L = 1 := finrank_span_singleton hflow_ne
  have hr12 : Module.finrank ℝ ↥(E₁ ⊔ E₂) = 2 * d - 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
    rw [hinf12, finrank_bot, add_zero, hr1, hr2] at h
    omega
  have hr12L : Module.finrank ℝ ↥(E₁ ⊔ E₂ ⊔ L) = 2 * d - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (E₁ ⊔ E₂) L
    rw [hinf12L, finrank_bot, add_zero, hr12, hrL] at h
    omega
  have hrK : Module.finrank ℝ K = 2 * d - 1 := finrank_ker_fderiv_ham hG hd hq₀
  exact Submodule.eq_of_le_of_finrank_eq hle (hr12L.trans hrK.symm)

/-- **At-Most-One Vertically Tangent Contact Time along a Geodesic on a Simple Manifold:**
If `F : Phase d → ℝ` is flow-invariant (`∀ s q, F (metricFlow s q) = F q`), differentiable at
`q₀`, `φ_{t₁} q₀`, `φ_{t₂} q₀` (`t₁ ≠ t₂` in `[a, b]`), and `dF(q₀)` does NOT vanish identically
on the energy-shell tangent space `ker (dH(q₀))`, then at least one of `t₁, t₂` admits a unit-sphere
fibre direction `w` with `⟪w, G p_t ξ_t⟫ = 0` and **`fderiv ℝ F (φ_t q₀) (0, w) < 0`**. -/
theorem flowInvariant_nondegenerate_at_most_one_bad_time (hd : 1 ≤ d)
    {U : Set (Ed d)} (hSimple : IsMetricSimpleOn hG hR U)
    {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2)
    {a b : ℝ} (hγU : ∀ s ∈ Icc a b, (metricFlow hG hR s q₀).1 ∈ U)
    {F : Phase d → ℝ} (hFinv : ∀ s q, F (metricFlow hG hR s q) = F q)
    (hFdiff0 : DifferentiableAt ℝ F q₀)
    (hFnd : ∃ z ∈ LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap, fderiv ℝ F q₀ z ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hne : t₁ ≠ t₂)
    (hFdiff1 : DifferentiableAt ℝ F (metricFlow hG hR t₁ q₀))
    (hFdiff2 : DifferentiableAt ℝ F (metricFlow hG hR t₂ q₀)) :
    (∃ w : Ed d, ⟪w, G (metricFlow hG hR t₁ q₀).1 (metricFlow hG hR t₁ q₀).2⟫ = 0 ∧
        fderiv ℝ F (metricFlow hG hR t₁ q₀) (0, w) < 0) ∨
    (∃ w : Ed d, ⟪w, G (metricFlow hG hR t₂ q₀).1 (metricFlow hG hR t₂ q₀).2⟫ = 0 ∧
        fderiv ℝ F (metricFlow hG hR t₂ q₀) (0, w) < 0) := by
  have hF_flow : fderiv ℝ F q₀ (flowVec hG hR q₀) = 0 := by
    have hd0 : HasDerivAt (fun s => metricFlow hG hR s q₀) (flowVec hG hR q₀) 0 := by
      have h := metricFlow_hasDerivAt_cutoff hG hR q₀ 0
      rwa [metricFlow_zero] at h
    have hfd : HasFDerivAt F (fderiv ℝ F q₀) (metricFlow hG hR 0 q₀) := by
      rw [metricFlow_zero]; exact hFdiff0.hasFDerivAt
    have hcomp : HasDerivAt (fun s => F (metricFlow hG hR s q₀))
        (fderiv ℝ F q₀ (flowVec hG hR q₀)) 0 :=
      hfd.comp_hasDerivAt (0 : ℝ) hd0
    have hconst : (fun s => F (metricFlow hG hR s q₀)) = fun _ => F q₀ := by
      funext s; exact hFinv s q₀
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (F q₀))
  have hpull : ∀ (t : ℝ), DifferentiableAt ℝ F (metricFlow hG hR t q₀) → ∀ z : Phase d,
      fderiv ℝ F (metricFlow hG hR t q₀) (fderiv ℝ (metricFlow hG hR t) q₀ z) =
        fderiv ℝ F q₀ z := by
    intro t hFt z
    have hc := (hFt.hasFDerivAt.comp q₀ (differentiable_metricFlow hG hR t q₀).hasFDerivAt).fderiv
    have hfun : (F ∘ metricFlow hG hR t) = F := funext (hFinv t)
    rw [hfun] at hc
    exact congrArg (fun L : Phase d →L[ℝ] ℝ => L z) hc.symm
  -- If `fderiv F (φ_{t_i} q₀) (0, w) = 0` for all sphere-tangent `w` at BOTH `t₁` and `t₂`, then
  -- `ker (dH(q₀)) = E₁ ⊔ E₂ ⊔ ℝ ∙ flowVec ≤ ker (dF(q₀))`, contradicting `hFnd`.
  by_contra hnone
  push Not at hnone
  have hvan : ∀ (t : ℝ) (hFt : DifferentiableAt ℝ F (metricFlow hG hR t q₀)),
      (∀ w : Ed d, ⟪w, G (metricFlow hG hR t q₀).1 (metricFlow hG hR t q₀).2⟫ = 0 →
        0 ≤ fderiv ℝ F (metricFlow hG hR t q₀) (0, w)) →
      vertSubspace hG hR q₀ t ≤ LinearMap.ker (fderiv ℝ F q₀).toLinearMap := by
    intro t hFt hge z hz
    rw [mem_vertSubspace_iff] at hz
    rw [LinearMap.mem_ker]
    change fderiv ℝ F q₀ z = 0
    rw [← hpull t hFt z]
    set w := (fderiv ℝ (metricFlow hG hR t) q₀ z).2
    have hv : fderiv ℝ (metricFlow hG hR t) q₀ z = ((0 : Ed d), w) := Prod.ext hz.1 rfl
    rw [hv]
    have hp : 0 ≤ fderiv ℝ F (metricFlow hG hR t q₀) ((0 : Ed d), w) := hge w hz.2
    have hm : 0 ≤ fderiv ℝ F (metricFlow hG hR t q₀) ((0 : Ed d), -w) :=
      hge (-w) (by rw [inner_neg_left, hz.2, neg_zero])
    have hneg : fderiv ℝ F (metricFlow hG hR t q₀) ((0 : Ed d), -w) =
        -fderiv ℝ F (metricFlow hG hR t q₀) ((0 : Ed d), w) := by
      rw [show ((0 : Ed d), -w) = -((0 : Ed d), w) by ext <;> simp, map_neg]
    linarith
  have hE1 := hvan t₁ hFdiff1 hnone.1
  have hE2 := hvan t₂ hFdiff2 hnone.2
  have hL : (ℝ ∙ flowVec hG hR q₀) ≤ LinearMap.ker (fderiv ℝ F q₀).toLinearMap := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact hF_flow
  have hspan := vertSubspace_sup_eq_ker_ham hG hR hd hSimple hq₀ hγU ht₁ ht₂ hne
  have hle : LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap ≤
      LinearMap.ker (fderiv ℝ F q₀).toLinearMap := by
    rw [← hspan]
    exact sup_le (sup_le hE1 hE2) hL
  rcases hFnd with ⟨z, hzK, hzF⟩
  exact hzF (hle hzK)

end JacobiTransversality

/-! ## Section 3: Open-cone exterior sublevel & Non-Abelian Isolated-Contact Theorem -/

section IsolatedContact

variable {d : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) {R₀ : ℝ} (hR : 0 < R₀)

include hG in
/-- **Open-cone sublevel patch from negative fibre variation:**
If `F : Phase d → ℝ` is continuous, differentiable at `(p, ξ₀)` (`p ∈ U`, `U` open,
`⟪ξ₀, G p ξ₀⟫ = 1`), and admits a sphere-tangent vector `w` with `fderiv ℝ F (p, ξ₀) (0, w) < 0`,
then there exist a spatial ball `ball p δ ⊆ U`, a nearby unit direction `ξ₁` (`⟪ξ₁, G p ξ₁⟫ = 1`),
and a radius `ε > 0` such that `F (x, ξ) < F (p, ξ₀)` for ALL `x ∈ ball p δ` and ALL unit
covectors `ξ` with `‖ξ - ξ₁‖ < ε`. -/
theorem exists_open_cone_sublevel
    {U : Set (Ed d)} (hUopen : IsOpen U) {p ξ₀ : Ed d} (hp : p ∈ U) (hξ₀ : ⟪ξ₀, G p ξ₀⟫ = 1)
    {F : Phase d → ℝ} (hFcont : Continuous F) (hFdiff : DifferentiableAt ℝ F (p, ξ₀))
    {w : Ed d} (hw : ⟪w, G p ξ₀⟫ = 0) (hneg : fderiv ℝ F (p, ξ₀) (0, w) < 0) :
    ∃ δ > 0, ∃ ξ₁ : Ed d, ∃ ε > 0,
      ball p δ ⊆ U ∧
      ⟪ξ₁, G p ξ₁⟫ = 1 ∧
      ∀ x ∈ ball p δ, ∀ ξ : Ed d, ⟪ξ, G x ξ⟫ = 1 → ‖ξ - ξ₁‖ < ε → F (x, ξ) < F (p, ξ₀) := by
  have hwne : w ≠ 0 := by
    intro h0
    rw [h0, show ((0 : Ed d), (0 : Ed d)) = 0 from rfl, map_zero] at hneg
    exact lt_irrefl 0 hneg
  have hpos : 0 < ⟪w, G p w⟫ := hG.pos p w hwne
  set N : ℝ := Real.sqrt ⟪w, G p w⟫
  have hN : 0 < N := Real.sqrt_pos.2 hpos
  set u : Ed d := N⁻¹ • w
  have hu_norm : ⟪u, G p u⟫ = 1 := by
    simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
    have hsq : N ^ 2 = ⟪w, G p w⟫ := Real.sq_sqrt hpos.le
    have hNne : N ≠ 0 := hN.ne'
    calc N⁻¹ * (N⁻¹ * ⟪w, G p w⟫) = (N⁻¹ * N⁻¹) * N ^ 2 := by rw [hsq]; ring
      _ = 1 := by field_simp [hNne]
  have hu_orth : ⟪u, G p ξ₀⟫ = 0 := by simp [u, real_inner_smul_left, hw]
  have hu_orth' : ⟪ξ₀, G p u⟫ = 0 := by rw [← hG.symm, real_inner_comm]; exact hu_orth
  have hu_neg : fderiv ℝ F (p, ξ₀) (0, u) < 0 := by
    have heq : ((0 : Ed d), u) = N⁻¹ • ((0 : Ed d), w) := by ext <;> simp [u]
    rw [heq, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hN) hneg
  set γ : ℝ → Ed d := fun s => Real.cos s • ξ₀ + Real.sin s • u
  have hγ_sphere : ∀ s, ⟪γ s, G p (γ s)⟫ = 1 := fun s => by
    simp only [γ, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hξ₀, hu_norm, hu_orth, hu_orth']
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hγd : HasDerivAt γ u 0 := by
    have h1 := (Real.hasDerivAt_cos 0).smul_const ξ₀
    have h2 := (Real.hasDerivAt_sin 0).smul_const u
    have h3 := h1.fun_add h2
    simpa only [γ, Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] using h3
  have hFd : HasDerivAt (fun s => F (p, γ s)) (fderiv ℝ F (p, ξ₀) (0, u)) 0 := by
    have hpair : HasDerivAt (fun s => (p, γ s)) ((0 : Ed d), u) 0 :=
      (hasDerivAt_const (0 : ℝ) p).prodMk hγd
    have hfd : HasFDerivAt F (fderiv ℝ F (p, ξ₀)) (p, γ 0) := by
      simpa [γ] using hFdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hpair
  -- Since `(F(p, γ s) - F(p, ξ₀)) / s → fderiv F (0, u) < 0` as `s → 0⁺`, pick `s₀ > 0` with `<`:
  have hslope := hasDerivAt_iff_tendsto_slope.mp hFd
  have hev_neg : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope (fun r => F (p, γ r)) 0 s < 0 :=
    hslope.eventually (gt_mem_nhds hu_neg)
  have hev_pos : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun r => F (p, γ r)) 0 s < 0 :=
    hev_neg.filter_mono (nhdsWithin_mono 0 fun s hs => ne_of_gt hs)
  have hev_both : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun r => F (p, γ r)) 0 s < 0 ∧ 0 < s :=
    hev_pos.and self_mem_nhdsWithin
  obtain ⟨s₀, hs₀_neg, hs₀_pos⟩ := hev_both.exists
  have hF_lt : F (p, γ s₀) < F (p, ξ₀) := by
    rw [slope_def_field, sub_zero] at hs₀_neg
    have hγ0 : γ 0 = ξ₀ := by simp [γ]
    rw [hγ0] at hs₀_neg
    have hsub : F (p, γ s₀) - F (p, ξ₀) < 0 := by
      have := mul_neg_of_neg_of_pos hs₀_neg hs₀_pos
      rwa [div_mul_cancel₀ _ hs₀_pos.ne'] at this
    linarith
  set ξ₁ : Ed d := γ s₀
  -- Open neighborhood of `(p, ξ₁)` inside `{q | F q < F (p, ξ₀)}`:
  have hopen_sub : IsOpen {q : Phase d | F q < F (p, ξ₀)} :=
    isOpen_lt hFcont continuous_const
  obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.mp hopen_sub (p, ξ₁) hF_lt
  obtain ⟨r₂, hr₂, hball_U⟩ := Metric.isOpen_iff.mp hUopen p hp
  set δ : ℝ := min r₁ r₂
  have hδ : 0 < δ := lt_min hr₁ hr₂
  refine ⟨δ, hδ, ξ₁, r₁, hr₁, ?_, hγ_sphere s₀, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_right r₁ r₂)).trans hball_U
  · intro x hx ξ _ hξ
    have hdist : dist (x, ξ) (p, ξ₁) < r₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left r₁ r₂), ?_⟩
      rwa [dist_eq_norm]
    exact hball_sub hdist

/-- **Non-Abelian Exterior-Ball Isolated-Contact Theorem on Simple `d`-Manifolds (`d ≥ 2`, NO
Strictly Convex Foliation!):**
Let `(U, G)` be a simple `d`-dimensional Riemannian domain (`hd : 2 ≤ d`,
`hSimple : IsMetricSimpleOn hG hR U`), let `C₁, C₂` be smooth connections + Higgs fields over any
complete real normed algebra `R`, and let `W : Phase d → R` be a transport solution on `U`.
Suppose `F : Phase d → ℝ` is continuous and flow-invariant on geodesic space, differentiable along
a unit-speed geodesic chord `γ([a, b]) ⊆ U` (`q₀` on the unit shell `H = 1/2`) with
`dF(q₀)|_{ker(dH(q₀))} ≠ 0`, and `W` agrees with a differentiable gauge `u : Ed d → R` on the
exterior sublevel `{q | q.1 ∈ U ∧ metricHam G q = 1/2 ∧ F q < F q₀}`.

Then:
1. **Isolated (at most one) contact time:** the set `B` of times `t ∈ [a, b]` around which the
   gauge equations `du + A₁ u - u A₂ = 0` and `Φ₁ u - u Φ₂ = 0` fail to lock on an open spatial
   ball is a **subsingleton** (`∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ = t₂`).
2. **Vertical tangency at contact:** at any `t* ∈ B`, `vertSubspace hG hR q₀ t* ≤ ker (dF(q₀))`.
3. **All-direction propagation up to the isolated contact point:** for ANY `t* ∈ [a, b]` with
   `B ⊆ {t*}` (or for all `[a, b]` if `B = ∅`):
   - if `W(φ_a q₀) = u(γ(a))`, then `W(φ_t q₀) = u(γ(t))` for ALL `t ∈ Ico a t*`;
   - if `W(φ_b q₀) = u(γ(b))`, then `W(φ_t q₀) = u(γ(t))` for ALL `t ∈ Ioc t* b`;
   - if `B = ∅` and `W(φ_a q₀) = u(γ(a))`, then `W(φ_t q₀) = u(γ(t))` for ALL `t ∈ Icc a b`. -/
theorem naIsolatedContact_of_simple (hd : 2 ≤ d)
    {U : Set (Ed d)} (hSimple : IsMetricSimpleOn hG hR U)
    (C₁ C₂ : NAConnection d R) {W : Phase d → R} {u : Ed d → R}
    (hu : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (hW_ode : ∀ q : Phase d, q.1 ∈ U → metricHam G q = 1 / 2 →
      HasDerivAt (fun s => W (metricFlow hG hR s q))
        (-atten G C₁ q * W q + W q * atten G C₂ q) 0)
    {q₀ : Phase d} (hq₀ : metricHam G q₀ = 1 / 2)
    {a b : ℝ} (hγU : ∀ s ∈ Icc a b, (metricFlow hG hR s q₀).1 ∈ U)
    {F : Phase d → ℝ} (hFcont : Continuous F)
    (hFinv : ∀ s q, F (metricFlow hG hR s q) = F q)
    (hFdiff0 : DifferentiableAt ℝ F q₀)
    (hFdiff_arc : ∀ t ∈ Icc a b, DifferentiableAt ℝ F (metricFlow hG hR t q₀))
    (hFnd : ∃ z ∈ LinearMap.ker (fderiv ℝ (metricHam G) q₀).toLinearMap, fderiv ℝ F q₀ z ≠ 0)
    (hreg_sub : ∀ q : Phase d, q.1 ∈ U → metricHam G q = 1 / 2 → F q < F q₀ → W q = u q.1) :
    let LockedAt (x : Ed d) : Prop :=
      (∀ v : Ed d, fderiv ℝ u x v + C₁.A x v * u x - u x * C₂.A x v = 0) ∧
        C₁.Φ x * u x - u x * C₂.Φ x = 0
    let BadTimes : Set ℝ :=
      {t ∈ Icc a b | ¬ ∃ δ > 0, ball (metricFlow hG hR t q₀).1 δ ⊆ U ∧
        ∀ x ∈ ball (metricFlow hG hR t q₀).1 δ, LockedAt x}
    BadTimes.Subsingleton ∧
    (∀ t ∈ BadTimes,
      vertSubspace hG hR q₀ t ≤ LinearMap.ker (fderiv ℝ F q₀).toLinearMap) ∧
    (BadTimes = ∅ → W (metricFlow hG hR a q₀) = u (metricFlow hG hR a q₀).1 →
      ∀ t ∈ Icc a b, W (metricFlow hG hR t q₀) = u (metricFlow hG hR t q₀).1) ∧
    (∀ tStar ∈ Icc a b, BadTimes ⊆ {tStar} →
      (W (metricFlow hG hR a q₀) = u (metricFlow hG hR a q₀).1 →
        ∀ t ∈ Ico a tStar, W (metricFlow hG hR t q₀) = u (metricFlow hG hR t q₀).1) ∧
      (W (metricFlow hG hR b q₀) = u (metricFlow hG hR b q₀).1 →
        ∀ t ∈ Ioc tStar b, W (metricFlow hG hR t q₀) = u (metricFlow hG hR t q₀).1)) := by
  dsimp only
  set LockedAt : Ed d → Prop := fun x =>
    (∀ v : Ed d, fderiv ℝ u x v + C₁.A x v * u x - u x * C₂.A x v = 0) ∧
      C₁.Φ x * u x - u x * C₂.Φ x = 0
  set BadTimes : Set ℝ :=
    {t ∈ Icc a b | ¬ ∃ δ > 0, ball (metricFlow hG hR t q₀).1 δ ⊆ U ∧
      ∀ x ∈ ball (metricFlow hG hR t q₀).1 δ, LockedAt x}
  -- Helper 1: a negative fibre variation at `t ∈ [a, b]` locks the gauge on a ball around `γ(t)`:
  have hlock_of_neg : ∀ t ∈ Icc a b,
      (∃ w : Ed d, ⟪w, G (metricFlow hG hR t q₀).1 (metricFlow hG hR t q₀).2⟫ = 0 ∧
        fderiv ℝ F (metricFlow hG hR t q₀) (0, w) < 0) →
      t ∉ BadTimes := by
    intro t ht ⟨w, hw, hneg⟩ hbad
    set pt := (metricFlow hG hR t q₀).1
    set ξt := (metricFlow hG hR t q₀).2
    have hqt_unit : ⟪ξt, G pt ξt⟫ = 1 := by
      have hm := metricFlow_ham hG hR q₀ t
      rw [hq₀] at hm; unfold metricHam at hm; linarith
    obtain ⟨δ, hδ, ξ₁, ε, hε, hballU, hξ₁_unit, hsub_lt⟩ :=
      exists_open_cone_sublevel hG hSimple.isOpen (hγU t ht) hqt_unit
        hFcont (hFdiff_arc t ht) hw hneg
    have hξ₁_ne : ξ₁ ≠ 0 := by
      intro h0; rw [h0, inner_zero_left] at hξ₁_unit; norm_num at hξ₁_unit
    have hnorm_pos : ∀ x : Ed d, 0 < Real.sqrt ⟪ξ₁, G x ξ₁⟫ := fun x =>
      Real.sqrt_pos.2 (hG.pos x ξ₁ hξ₁_ne)
    set dir : Ed d → Ed d := fun x => (Real.sqrt ⟪ξ₁, G x ξ₁⟫)⁻¹ • ξ₁
    have hdir_unit : ∀ x : Ed d, ⟪dir x, G x (dir x)⟫ = 1 := fun x => by
      simp only [dir, map_smul, real_inner_smul_left, real_inner_smul_right]
      have hpos : 0 < ⟪ξ₁, G x ξ₁⟫ := hG.pos x ξ₁ hξ₁_ne
      set N := Real.sqrt ⟪ξ₁, G x ξ₁⟫
      have hNne : N ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      have hsq : N ^ 2 = ⟪ξ₁, G x ξ₁⟫ := Real.sq_sqrt hpos.le
      calc N⁻¹ * (N⁻¹ * ⟪ξ₁, G x ξ₁⟫) = (N⁻¹ * N⁻¹) * N ^ 2 := by rw [hsq]; ring
        _ = 1 := by field_simp [hNne]
    have hξ₁_pt : ⟪ξ₁, G pt ξ₁⟫ = 1 := hξ₁_unit
    have hdir_pt : dir pt = ξ₁ := by simp [dir, hξ₁_pt]
    have hdir_cont : Continuous dir := by
      have hinner_cont : Continuous (fun x : Ed d => ⟪ξ₁, G x ξ₁⟫) :=
        continuous_const.inner (hG.smooth.continuous.clm_apply continuous_const)
      exact ((Real.continuous_sqrt.comp hinner_cont).inv₀ fun x => (hnorm_pos x).ne').smul
        continuous_const
    have hopen_dir : IsOpen {x : Ed d | ‖dir x - ξ₁‖ < ε / 2} :=
      isOpen_lt ((hdir_cont.sub continuous_const).norm) continuous_const
    have hpt_dir : pt ∈ {x : Ed d | ‖dir x - ξ₁‖ < ε / 2} := by
      simp [hdir_pt, half_pos hε]
    obtain ⟨δ₁, hδ₁, hball_dir⟩ := Metric.isOpen_iff.mp hopen_dir pt hpt_dir
    set δ' : ℝ := min δ δ₁
    have hδ' : 0 < δ' := lt_min hδ hδ₁
    have hball'U : ball pt δ' ⊆ U :=
      (Metric.ball_subset_ball (min_le_left δ δ₁)).trans hballU
    have hball'ball : ball pt δ' ⊆ closedBall (0 : Ed d) R₀ :=
      hball'U.trans hSimple.subset_ball
    apply hbad.2
    refine ⟨δ', hδ', hball'U, fun x hx => ?_⟩
    have hdir_x_near : ‖dir x - ξ₁‖ < ε / 2 :=
      hball_dir (Metric.ball_subset_ball (min_le_right δ δ₁) hx)
    have hreg_x : ∀ y ∈ ball pt δ', ∀ ξ : Ed d, ⟪ξ, G y ξ⟫ = 1 → ‖ξ - dir x‖ < ε / 2 →
        W (y, ξ) = u y := by
      intro y hy ξ hξ hξnear
      have hξ_tri : ‖ξ - ξ₁‖ < ε := by
        have htri := norm_sub_le_norm_sub_add_norm_sub ξ (dir x) ξ₁
        linarith
      have hFy_lt : F (y, ξ) < F q₀ := by
        have hlt := hsub_lt y (Metric.ball_subset_ball (min_le_left δ δ₁) hy) ξ hξ hξ_tri
        have hFq : F (pt, ξt) = F q₀ := hFinv t q₀
        rwa [hFq] at hlt
      exact hreg_sub (y, ξ) (hball'U hy) (by simp [metricHam, hξ]) hFy_lt
    exact naRegular_locks_gauge hd hG hR C₁ C₂ isOpen_ball hball'ball
      (fun y hy => hu y (hball'U hy))
      (fun q hq hqH => hW_ode q (hball'U hq) hqH)
      (half_pos hε) hreg_x x hx (hdir_unit x)
  -- Helper 2: `W` satisfies the matrix transport ODE along `r ↦ metricFlow hG hR r q₀` at every
  -- `s ∈ Icc a b`.
  have hW_ode_arc : ∀ s ∈ Icc a b,
      HasDerivAt (fun r => W (metricFlow hG hR r q₀))
        (-atten G C₁ (metricFlow hG hR s q₀) * W (metricFlow hG hR s q₀) +
          W (metricFlow hG hR s q₀) * atten G C₂ (metricFlow hG hR s q₀)) s := by
    intro s hs
    set qs := metricFlow hG hR s q₀
    have hqsH : metricHam G qs = 1 / 2 := by rw [metricFlow_ham, hq₀]
    have hd0 := hW_ode qs (hγU s hs) hqsH
    let subS : ℝ → ℝ := fun r => r - s
    have hsub : HasDerivAt subS 1 s := (hasDerivAt_id s).sub_const s
    have hd0' : HasDerivAt (fun r : ℝ => W (metricFlow hG hR r qs))
        (-atten G C₁ qs * W qs + W qs * atten G C₂ qs) (subS s) := by
      simpa only [subS, sub_self] using hd0
    have hcomp : HasDerivAt (fun r : ℝ => W (metricFlow hG hR (r - s) qs))
        (-atten G C₁ qs * W qs + W qs * atten G C₂ qs) s := by
      simpa only [Function.comp_def, subS, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hd0'.hasFDerivAt.comp_hasDerivAt s hsub
    have hfun : (fun r : ℝ => W (metricFlow hG hR (r - s) qs)) =
        fun r : ℝ => W (metricFlow hG hR r q₀) := by
      funext r
      simp only [qs, ← metricFlow_add, sub_add_cancel]
    rw [hfun] at hcomp
    exact hcomp
  set U_lock : Set (Ed d) := {x ∈ U | LockedAt x}
  have hU_lock_ball : U_lock ⊆ closedBall (0 : Ed d) R₀ := fun x hx => hSimple.subset_ball hx.1
  have hγ_lock_of_not_bad : ∀ s ∈ Icc a b, s ∉ BadTimes → (metricFlow hG hR s q₀).1 ∈ U_lock := by
    intro s hs hnb
    refine ⟨hγU s hs, ?_⟩
    have hex : ∃ δ > 0, ball (metricFlow hG hR s q₀).1 δ ⊆ U ∧
        ∀ x ∈ ball (metricFlow hG hR s q₀).1 δ, LockedAt x := by
      by_contra hno
      exact hnb ⟨hs, hno⟩
    rcases hex with ⟨δ, hδ, _, hlock⟩
    exact hlock _ (Metric.mem_ball_self hδ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `BadTimes.Subsingleton`
    intro t₁ ht₁ t₂ ht₂
    by_contra hne
    have hd1 : 1 ≤ d := le_trans (by norm_num) hd
    rcases flowInvariant_nondegenerate_at_most_one_bad_time hG hR hd1 hSimple hq₀ hγU
        hFinv hFdiff0 hFnd ht₁.1 ht₂.1 hne (hFdiff_arc t₁ ht₁.1) (hFdiff_arc t₂ ht₂.1) with
      h1 | h2
    · exact hlock_of_neg t₁ ht₁.1 h1 ht₁
    · exact hlock_of_neg t₂ ht₂.1 h2 ht₂
  · -- (2) Vertical tangency at every bad time `t ∈ BadTimes`
    intro t ht z hz
    rw [mem_vertSubspace_iff] at hz
    rw [LinearMap.mem_ker]
    have hpull : fderiv ℝ F (metricFlow hG hR t q₀) (fderiv ℝ (metricFlow hG hR t) q₀ z) =
        fderiv ℝ F q₀ z := by
      have hc := ((hFdiff_arc t ht.1).hasFDerivAt.comp q₀
        (differentiable_metricFlow hG hR t q₀).hasFDerivAt).fderiv
      have hfun : (F ∘ metricFlow hG hR t) = F := funext (hFinv t)
      rw [hfun] at hc
      exact congrArg (fun L : Phase d →L[ℝ] ℝ => L z) hc.symm
    change fderiv ℝ F q₀ z = 0
    rw [← hpull]
    set w := (fderiv ℝ (metricFlow hG hR t) q₀ z).2
    have hv : fderiv ℝ (metricFlow hG hR t) q₀ z = ((0 : Ed d), w) := Prod.ext hz.1 rfl
    rw [hv]
    have hge : ∀ w' : Ed d,
        ⟪w', G (metricFlow hG hR t q₀).1 (metricFlow hG hR t q₀).2⟫ = 0 →
        0 ≤ fderiv ℝ F (metricFlow hG hR t q₀) (0, w') := by
      intro w' hw'
      by_contra hlt
      push Not at hlt
      exact hlock_of_neg t ht.1 ⟨w', hw', hlt⟩ ht
    have hp := hge w hz.2
    have hm := hge (-w) (by rw [inner_neg_left, hz.2, neg_zero])
    have hneg : fderiv ℝ F (metricFlow hG hR t q₀) ((0 : Ed d), -w) =
        -fderiv ℝ F (metricFlow hG hR t q₀) ((0 : Ed d), w) := by
      rw [show ((0 : Ed d), -w) = -((0 : Ed d), w) by ext <;> simp, map_neg]
    linarith
  · -- (3) Full-orbit propagation when `BadTimes = ∅`
    intro hempty hWa t ht
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, le_trans ht.1 ht.2⟩
    refine naRegular_propagate_along_geodesic hG hR C₁ C₂ hU_lock_ball
      (fun x hx => hu x hx.1) (fun x hx => hx.2.1) (fun x hx => hx.2.2)
      hq₀ ha_mem (fun s hs => hγ_lock_of_not_bad s hs (by rw [hempty]; simp))
      hW_ode_arc hWa t ht
  · -- (4) Two-sided propagation up to the isolated contact time `tStar`
    intro tStar htStar hsub
    refine ⟨?_, ?_⟩
    · intro hWa t ht
      have hsub_Icc : Icc a t ⊆ Icc a b := fun s hs =>
        ⟨hs.1, le_trans hs.2 (le_trans ht.2.le htStar.2)⟩
      refine naRegular_propagate_along_geodesic hG hR C₁ C₂ hU_lock_ball
        (fun x hx => hu x hx.1) (fun x hx => hx.2.1) (fun x hx => hx.2.2)
        hq₀ ⟨le_rfl, ht.1⟩ (fun s hs => hγ_lock_of_not_bad s (hsub_Icc hs) (fun hbad => by
          have hs_eq : s = tStar := hsub hbad
          linarith [hs.2, ht.2]))
        (fun s hs => hW_ode_arc s (hsub_Icc hs)) hWa t ⟨ht.1, le_rfl⟩
    · intro hWb t ht
      have hsub_Icc : Icc t b ⊆ Icc a b := fun s hs =>
        ⟨le_trans htStar.1 (le_trans ht.1.le hs.1), hs.2⟩
      refine naRegular_propagate_along_geodesic hG hR C₁ C₂ hU_lock_ball
        (fun x hx => hu x hx.1) (fun x hx => hx.2.1) (fun x hx => hx.2.2)
        hq₀ ⟨ht.2, le_rfl⟩ (fun s hs => hγ_lock_of_not_bad s (hsub_Icc hs) (fun hbad => by
          have hs_eq : s = tStar := hsub hbad
          linarith [hs.1, ht.1]))
        (fun s hs => hW_ode_arc s (hsub_Icc hs)) hWb t ⟨le_rfl, ht.2⟩

end IsolatedContact

end MathlibExt.Analysis.Scattering.NonAbelianIsolatedContact3D
