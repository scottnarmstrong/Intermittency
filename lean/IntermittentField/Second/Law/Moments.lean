module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.shellPotential
import AnomalousScaling.Root.Defs.Shell
import IntermittentField.Second.C1.Basic

/-! # Moments of the potentials `ψ^{[k]}` of the unit shells

`sections/10-second.tex:104` ("`sup_D |∇ψ_(s)|` and `L_(s)` have moments of every order"). Under the
law `μ₀` of the zero shell, `sup_D (|ψ| + |Dψ|)` of `x ↦ G(3^k x)` has every moment
(`srlaw_moment`), and so do the marks `∂_b ψ_a(x)` (`srlaw_mark_moment`). Lemma 13.2(i)
(`srone_bound`) bounds both by `3^k sup_{3^k D̄} |∇G|`, whose moments are AZ's (e.root.shell),
`AnomalousScaling.Root.eLpNorm_shellSize_le`, from (J1) and (J2).
-/

public section

open MeasureTheory Homogenization Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A compact set is covered by finitely many closures of unit cubes. -/
private theorem srlaw_cover {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ (n : ℕ) (z : Fin n → Vec d), K ⊆ ⋃ i, closure (cube (z i) 0) := by
  have hmem (z : Vec d) : z ∈ cube z 0 :=
    ⟨0, mem_openCubeSet_originCube_iff.2 fun i ↦ by norm_num, add_zero z⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : Vec d ↦ cube z 0)
    (fun z ↦ (cube_isDomain z 0).1) fun x _ ↦ mem_iUnion.2 ⟨x, hmem x⟩
  refine ⟨t.card, fun i ↦ (t.equivFin.symm i).1, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
  exact mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, subset_closure (by simpa using hxz)⟩

omit [NeZero d] in
/-- The sup over a compact set of the size of the zero shell has every moment under its law. -/
private theorem srlaw_shellSize_moment (M : ABKModel d) {μ₀ : Measure (ShellField d)}
    (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) {K : Set (Vec d)} (hK : IsCompact K) {p : ℝ}
    (hp : 1 ≤ p) : ∫⁻ G, Root.shellSize M.gamma 0 K G ^ p ∂μ₀ < ⊤ := by
  obtain ⟨C, -, H⟩ := Root.eLpNorm_shellSize_le
  obtain ⟨n, z, hz⟩ := srlaw_cover hK
  have h := (H d M 0 K n z hz p hp).trans_lt ENNReal.ofReal_lt_top
  have hm : Measurable fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma 0 K (ω 0) :=
    (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply 0)
  have hp0 : 0 < p := one_pos.trans_le hp
  have h' := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hp0.le] at h'
  rw [← hlaw, lintegral_map ((Root.measurable_shellSize _ _ _).pow_const p)
    (ShellField.measurable_shellCoordinate 0)]
  simpa only [enorm_eq_self] using h'

omit [NeZero d] in
/-- The data of `ψ`: the divergence of `x ↦ G(3^k x) e_a` is bounded by `d 3^k sup |∇G|`. -/
private theorem srlaw_div_le (G : ShellField d) (k : ℕ) (a : Fin d) (x : Vec d) {N : ℝ}
    (hN : Book.Ch02.matrixOperatorNorm (G ((3 : ℝ) ^ k • x)) ≥ 0 ∧
      ShellField.matrixDerivativeNorm (ShellField.deriv G ((3 : ℝ) ^ k • x)) ≤ N) :
    |∑ l, fderiv ℝ (fun y ↦ (G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) l) x (Pi.single l 1)| ≤
      d * ((3 : ℝ) ^ k * N) := by
  have hterm (l : Fin d) :
      |fderiv ℝ (fun y ↦ (G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) l) x (Pi.single l 1)| ≤
        (3 : ℝ) ^ k * N := by
    have hG : HasFDerivAt (fun y : Vec d ↦ G ((3 : ℝ) ^ k • y))
        ((ShellField.deriv G ((3 : ℝ) ^ k • x)).comp
          ((3 : ℝ) ^ k • ContinuousLinearMap.id ℝ (Vec d))) x :=
      (G.hasFDerivAt _).comp x ((hasFDerivAt_id x).const_smul ((3 : ℝ) ^ k))
    have h := (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hG l) a)
    have e : (fun y : Vec d ↦ (G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) l) =
        fun y ↦ G ((3 : ℝ) ^ k • y) l a :=
      funext fun y ↦ by rw [mulVec_single_one]; rfl
    rw [e, h.fderiv]
    change |(ShellField.deriv G ((3 : ℝ) ^ k • x) ((3 : ℝ) ^ k • Pi.single l 1)) l a| ≤ _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Book.Ch02.abs_entry_le_matrixOperatorNorm _ _ _).trans
      ((ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ ?_).trans hN.2)
    change ‖WithLp.toLp 2 (Pi.single l (1 : ℝ) : Fin d → ℝ)‖ ≤ 1
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ hterm l).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Lemma 13.2(i) for `ψ` of `x ↦ G(3^k x)`: `sup_D (|ψ| + |Dψ|) ≤ A_k M_0(3^k D̄)(G)`. -/
private theorem srlaw_sup_le (d : ℕ) [NeZero d] (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (γ : ℝ) (G : ShellField d),
      (⨆ x ∈ cube (0 : Vec d) 0, ‖shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ +
        ‖fderiv ℝ (shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y))) x‖ₑ) ≤
      ENNReal.ofReal A * Root.shellSize γ 0 (closure (cube (0 : Vec d) k)) G := by
  obtain ⟨C, hC, H⟩ := srone_bound d
  refine ⟨2 * (C * (d * (3 : ℝ) ^ k)), by positivity, fun γ G ↦ ?_⟩
  have hK : IsCompact (closure (cube (0 : Vec d) k)) :=
    (cube_isDomain (0 : Vec d) k).2.1.isCompact_closure
  have hscale : MapsTo (fun x : Vec d ↦ (3 : ℝ) ^ k • x) (cube (0 : Vec d) 0)
      (cube (0 : Vec d) k) := fun x hx ↦ by
    rw [cube, zero_vadd, mem_openCubeSet_originCube_iff] at hx ⊢
    intro i
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    have h1 := (hx i).1
    have h2 := (hx i).2
    rw [zpow_zero] at h1 h2
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, zpow_natCast]
    constructor
    · linarith [mul_lt_mul_of_pos_left h1 h3]
    · linarith [mul_lt_mul_of_pos_left h2 h3]
  have hcl := hscale.closure (continuous_const_smul ((3 : ℝ) ^ k))
  have hne : (closure (cube (0 : Vec d) k)).Nonempty := (cube_isDomain (0 : Vec d) k).2.2.closure
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne (Root.rootContinuous_shellWeight 0 G).continuousOn
  set N := Root.shellWeight 0 G y₀ with hNdef
  have hDle (y : Vec d) (hy : y ∈ closure (cube (0 : Vec d) k)) :
      ShellField.matrixDerivativeNorm (ShellField.deriv G y) ≤ N := by
    refine le_trans ?_ (isMaxOn_iff.1 hmax y hy)
    rw [Root.shellWeight, zpow_zero, one_mul, mul_zero, zpow_zero, one_mul]
    exact (le_add_of_nonneg_left (Book.Ch02.matrixOperatorNorm_nonneg _)).trans
      (le_add_of_nonneg_right (ShellField.matrixSecondDerivativeNorm_nonneg _))
  have hN0 : 0 ≤ N := (ShellField.matrixDerivativeNorm_nonneg _).trans (hDle y₀ hy₀)
  have hsize : ENNReal.ofReal N ≤ Root.shellSize γ 0 (closure (cube (0 : Vec d) k)) G := by
    rw [Root.shellSize, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact le_iSup₂ (f := fun y (_ : y ∈ closure (cube (0 : Vec d) k)) ↦
      ENNReal.ofReal (Root.shellWeight 0 G y)) y₀ hy₀
  have hJ : ContDiff ℝ 2 (fun y : Vec d ↦ G ((3 : ℝ) ^ k • y)) :=
    G.contDiff_two.comp (contDiff_const_smul _)
  set B : ℝ := C * (d * ((3 : ℝ) ^ k * N)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbound (a : Fin d) := H _ hJ (Pi.single a 1) _ fun x hx ↦
    srlaw_div_le G k a x ⟨Book.Ch02.matrixOperatorNorm_nonneg _, hDle _ (hcl hx)⟩
  refine iSup₂_le fun x hx ↦ ?_
  have hψ : ‖shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB0).2 fun a ↦
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound a x hx)
  have hd (a : Fin d) : DifferentiableAt ℝ
      (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) x :=
    (((srone_spec hJ (Pi.single a 1)).1.mono subset_closure).contDiffAt
      ((cube_isDomain (0 : Vec d) 0).1.mem_nhds hx)).differentiableAt one_ne_zero
  have hDψ : ‖fderiv ℝ (shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y))) x‖ ≤ B := by
    have h : HasFDerivAt (shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)))
        (ContinuousLinearMap.pi fun a ↦ fderiv ℝ
          (shellResponseC1 fun y ↦ G ((3 : ℝ) ^ k • y) *ᵥ Pi.single a 1) x) x :=
      hasFDerivAt_pi.2 fun a ↦ (hd a).hasFDerivAt
    rw [h.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun w ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hB0 (norm_nonneg w))).2 fun a ↦ ?_
    exact ContinuousLinearMap.le_of_opNorm_le _
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hbound a x hx)) w
  rw [← ofReal_norm, ← ofReal_norm]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hψ) (ENNReal.ofReal_le_ofReal hDψ)).trans ?_
  rw [← ENNReal.ofReal_add hB0 hB0,
    show B + B = 2 * (C * (d * (3 : ℝ) ^ k)) * N by rw [hB]; ring,
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right hsize _

/-- **Moments of `ψ^{[k]}`** (10:104): under the law `μ₀` of the zero shell,
`sup_D (|ψ| + |Dψ|)`, for `ψ` the vector potential of `x ↦ G(3^k x)`, has every moment. -/
theorem srlaw_moment (μ₀ : Measure (ShellField d)) (M : ABKModel d) {γ cstar : ℝ}
    (_hM : IsShellModel M γ cstar) (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (k : ℕ) (p : ℝ)
    (hp : 1 ≤ p) :
    ∫⁻ G, (⨆ x ∈ cube (0 : Vec d) 0,
      ‖shellPotential (fun y ↦ (G : Vec d → Mat d) ((3 : ℝ) ^ k • y)) x‖ₑ +
      ‖fderiv ℝ (shellPotential (fun y ↦ (G : Vec d → Mat d) ((3 : ℝ) ^ k • y))) x‖ₑ) ^ p ∂μ₀
        < ⊤ := by
  obtain ⟨A, -, hA⟩ := srlaw_sup_le d k
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine (lintegral_mono fun G ↦ (ENNReal.rpow_le_rpow (hA M.gamma G) hp0).trans_eq
    (ENNReal.mul_rpow_of_nonneg _ _ hp0)).trans_lt ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofReal_ne_top)]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 ENNReal.ofReal_ne_top)
    (srlaw_shellSize_moment M hlaw (cube_isDomain (0 : Vec d) k).2.1.isCompact_closure hp)

/-- A mark `∂_b ψ_a(x)`, `x ∈ D`, is bounded by `sup_D (|ψ| + |Dψ|)`. -/
theorem srlaw_enorm_mark_le {J : Vec d → Mat d} (hJ : ContDiff ℝ 2 J) (a b : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ‖fderiv ℝ (shellResponseC1 fun y ↦ J y *ᵥ Pi.single a 1) x (Pi.single b 1)‖ₑ ≤
      ⨆ z ∈ cube (0 : Vec d) 0, ‖shellPotential J z‖ₑ + ‖fderiv ℝ (shellPotential J) z‖ₑ := by
  have h : HasFDerivAt (shellPotential J)
      (ContinuousLinearMap.pi fun c ↦ fderiv ℝ
        (shellResponseC1 fun y ↦ J y *ᵥ Pi.single c 1) x) x :=
    hasFDerivAt_pi.2 fun c ↦ ((((srone_spec hJ (Pi.single c 1)).1.mono subset_closure).contDiffAt
      ((cube_isDomain (0 : Vec d) 0).1.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ cube (0 : Vec d) 0) ↦
    ‖shellPotential J z‖ₑ + ‖fderiv ℝ (shellPotential J) z‖ₑ) x hx)
  refine le_trans ?_ le_add_self
  rw [← ofReal_norm, ← ofReal_norm, h.fderiv]
  refine ENNReal.ofReal_le_ofReal ((norm_le_pi_norm ((ContinuousLinearMap.pi fun c ↦ fderiv ℝ
    (shellResponseC1 fun y ↦ J y *ᵥ Pi.single c 1) x) (Pi.single b 1)) a).trans ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [Pi.norm_single, norm_one, mul_one]

/-- **Moments of the marks** (10:104): under the law `μ₀` of the zero shell, `∂_b ψ_a(x)`,
`x ∈ D`, for `ψ` of `x ↦ G(3^k x)`, has every moment. -/
theorem srlaw_mark_moment (μ₀ : Measure (ShellField d)) (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (k : ℕ) (p : ℝ)
    (hp : 1 ≤ p) (a b : Fin d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    ∫⁻ G, ‖fderiv ℝ (shellResponseC1 fun y ↦ (G : Vec d → Mat d) ((3 : ℝ) ^ k • y) *ᵥ
      Pi.single a 1) x (Pi.single b 1)‖ₑ ^ p ∂μ₀ < ⊤ :=
  (lintegral_mono fun G ↦ ENNReal.rpow_le_rpow
    (srlaw_enorm_mark_le (G.contDiff_two.comp (contDiff_const_smul _)) a b hx)
    (zero_le_one.trans hp)).trans_lt (srlaw_moment μ₀ M hM hlaw k p hp)

end

end IntermittentField
