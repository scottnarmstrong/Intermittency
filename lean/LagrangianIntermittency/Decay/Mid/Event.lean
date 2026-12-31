module

public import LagrangianIntermittency.Decay.Mid.Drift
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeError
public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.cubeError_eighth_moment_le
import LagrangianIntermittency.Decay.Semigroup.Times

/-!
# The good event of the intermediate frequencies (Proposition 4.8, Step 4)

`sections/12-decay.tex:40-44`. On all cells of scales `k₀ ≤ k ≤ k₁` of the cube `□_l`, the error
`ℰ(V)` and the drift size `D(V)` are at most `Θ`, outside an event of probability `≤ 4 e^{-1/γ}`.
Here `γ (l - k₀) ≤ K₀`, and `D(V)` is bounded by `d 3^{γk} W(V) / σ̄_k`, with `W` the weighted
size of the shells above the scale `k` (`lldec2b_weight`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Decay

variable {d : ℕ}

/-- Markov's inequality for a moment of order `q`. -/
private theorem lldec2b_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {g : Ω → ℝ≥0∞}
    {q A t : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (ht : 0 < t)
    (h : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal A) :
    μ {ω | ENNReal.ofReal t < g ω} ≤ ENNReal.ofReal ((A / t) ^ q) := by
  have h1 := (mul_meas_ge_le_pow_eLpNorm' μ (p := ENNReal.ofReal q) (f := g) (by simpa using hq)
    ENNReal.ofReal_ne_top (ENNReal.ofReal t)).trans
    (ENNReal.rpow_le_rpow h ENNReal.toReal_nonneg)
  rw [ENNReal.toReal_ofReal hq.le, ENNReal.ofReal_rpow_of_nonneg hA hq.le,
    ENNReal.ofReal_rpow_of_nonneg ht.le hq.le] at h1
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  rw [Real.div_rpow hA ht.le, ENNReal.ofReal_div_of_pos htq,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using htq)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  refine le_trans (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _) h1
  exact le_of_lt (α := ℝ≥0∞) hω

private theorem lldec2b_sum_weights {γ : ℝ} (hγ : γ ≤ 1 / 4) (k m : ℤ) :
    ∑ j ∈ Finset.Ioc k m, (3 : ℝ) ^ (-(1 - γ) * ((j : ℝ) - k)) ≤ 1 := by
  have h34 : (3 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 / 2 := by
    refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg zero_le_three _) (by norm_num)
      (four_ne_zero)).1 ?_
    rw [← Real.rpow_mul_natCast zero_le_three]
    norm_num [Real.rpow_neg]
  have e : Finset.Ioc k m =
      (Finset.range (m - k).toNat).image fun i : ℕ ↦ k + 1 + (i : ℤ) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(j - k - 1).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [e, Finset.sum_image fun a _ b _ h ↦ by simpa using h]
  refine (Finset.sum_le_sum (g := fun i : ℕ ↦ 1 / 2 * (1 / 2 : ℝ) ^ i) fun i _ ↦ ?_).trans ?_
  · rw [← pow_succ', show -(1 - γ) * (((k + 1 + (i : ℤ) : ℤ) : ℝ) - k) =
      -(1 - γ) * ((i + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast zero_le_three]
    refine pow_le_pow_left₀ (Real.rpow_nonneg zero_le_three _) (le_trans ?_ h34) _
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · rw [← Finset.mul_sum]
    linarith [sum_geometric_two_le (m - k).toNat]

/-- **Gaussian tail of `W`** (12:42-43): `P[W(x + □_k) > t] ≤ (C √q / t)^q` for every `q ≥ 1`. -/
theorem lldec2b_weight_tail :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d), M.gamma ≤ 1 / 4 →
      ∀ (k m : ℤ) (x : Vec d) (q t : ℝ), 1 ≤ q → 0 < t →
        M.P.toMeasure {ω | ENNReal.ofReal t < lldec2b_weight M.gamma k m (cube x k) ω} ≤
          ENNReal.ofReal ((C * Real.sqrt q / t) ^ q) := by
  obtain ⟨C, hC, hshell⟩ := Root.eLpNorm_shellSize_le
  refine ⟨2 * C, by linarith, fun d M hγ k m x q t hq ht ↦ ?_⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine lldec2b_markov _ (zero_lt_one.trans_le hq) (by positivity) ht ?_
  set w : ℤ → ℝ := fun j ↦ (3 : ℝ) ^ (-(1 - M.gamma) * ((j : ℝ) - k)) with hw
  have hw0 (j : ℤ) : 0 ≤ w j := Real.rpow_nonneg zero_le_three _
  set X : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun j ω ↦ Root.shellSize M.gamma j (cube x k) (ω j)
    with hX
  have hXm (j : ℤ) : Measurable (X j) :=
    (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply j)
  have e : lldec2b_weight M.gamma k m (cube x k) =
      ∑ j ∈ Finset.Ioc k m, fun ω ↦ ENNReal.ofReal (w j) * X j ω := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  have hB : 0 ≤ C * (2 * Real.sqrt q) := by positivity
  have hone (j : ℤ) (hj : j ∈ Finset.Ioc k m) :
      eLpNorm (X j) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * (2 * Real.sqrt q)) := by
    have hsub : cube x k ⊆ ⋃ i : Fin 1, closure (cube (![x] i) j) := by
      refine fun y hy ↦ Set.mem_iUnion.2 ⟨0, subset_closure ?_⟩
      rw [Matrix.cons_val_zero]
      have h3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ j :=
        zpow_le_zpow_right₀ (by norm_num) (Finset.mem_Ioc.1 hj).1.le
      obtain ⟨u, hu, rfl⟩ := hy
      refine ⟨u, ?_, rfl⟩
      rw [mem_openCubeSet_originCube_iff] at hu ⊢
      exact fun i ↦ ⟨(by linarith [(hu i).1]), (by linarith [(hu i).2])⟩
    refine (hshell d M j (cube x k) 1 ![x] hsub q hq).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h2 : Real.sqrt (Real.log (1 + ((1 : ℕ) : ℝ))) ≤ Real.sqrt q := by
      refine Real.sqrt_le_sqrt (le_trans ?_ hq)
      rw [Nat.cast_one, one_add_one_eq_two]
      linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
    linarith
  rw [e]
  refine (eLpNorm_sum_le (p := ENNReal.ofReal q) (by simpa using hq)).trans ?_
  have hterm (j : ℤ) (hj : j ∈ Finset.Ioc k m) :
      eLpNorm (fun ω ↦ ENNReal.ofReal (w j) * X j ω) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (w j * (C * (2 * Real.sqrt q))) := by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := X j) (c := (w j).toNNReal)
      ((hXm j).const_mul _).aestronglyMeasurable (ae_of_all _ fun ω ↦ le_rfl) _).trans ?_
    rw [ENNReal.ofReal_mul (hw0 j), ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_right (hone j hj) _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hw0 j) hB, ← Finset.sum_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (lldec2b_sum_weights hγ k m)
    hB).trans_eq (by ring))

/-- The number of cells of scales `k₀ ≤ k ≤ k₁ ≤ l` of `□_l` is at most
`exp((1 + d log 3)(l - k₀))`. -/
private theorem lldec2b_card {k₀ k₁ l : ℤ} (h01 : k₀ ≤ k₁) (h1 : k₁ ≤ l)
    (I : ℤ → Finset (Fin d → ℤ))
    (hI : ∀ k ≤ l, (I k : Set (Fin d → ℤ)) = cellIndex d k l) :
    (∑ k ∈ Finset.Icc k₀ k₁, ((I k).card : ℝ)) ≤
      Real.exp ((1 + d * Real.log 3) * ((l : ℝ) - k₀)) := by
  set N := (l - k₀).toNat with hN
  have hNr : (N : ℝ) = (l : ℝ) - k₀ := by
    have : (N : ℤ) = l - k₀ := by omega
    exact_mod_cast this
  have hcard (k : ℤ) (hk : k ∈ Finset.Icc k₀ k₁) : ((I k).card : ℝ) ≤ (3 : ℝ) ^ (d * N) := by
    obtain ⟨hk0, hk1⟩ := Finset.mem_Icc.1 hk
    have hkl : k ≤ l := hk1.trans h1
    rw [← Set.ncard_coe_finset, hI k hkl, TwoLevel.ncard_cellIndex_eq_pow hkl]
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  refine (Finset.sum_le_sum hcard).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, show (1 + d * Real.log 3) * ((l : ℝ) - k₀) =
    (N : ℝ) + ((d * N : ℕ) : ℝ) * Real.log 3 by push_cast [hNr]; ring, Real.exp_add,
    Real.exp_nat_mul, Real.exp_log three_pos]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc : (Finset.Icc k₀ k₁).card ≤ N + 1 := by
    rw [Int.card_Icc]
    omega
  refine le_trans ?_ (Real.add_one_le_exp _)
  exact_mod_cast hc

/-- **The event `𝒢`** (12:43-44). `Θ` depends only on `d`, `c*` and `K₀`. For `γ` small and all
cells `V` of scales `k₀ ≤ k ≤ k₁` of `□_l`, where `l ≤ m` and `γ (l - k₀) ≤ K₀`, one has on `𝒢`
`ℰ(V) ≤ Θ` and `d 3^{γk} W(V) / σ̄_k ≤ Θ`, with `P[𝒢ᶜ] ≤ 4 e^{-1/γ}`. -/
theorem lldec2b_event (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) :
    ∃ Θ γ₀ : ℝ, 0 ≤ Θ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ m l k₀ k₁ : ℤ, k₀ ≤ k₁ → k₁ ≤ l → l ≤ m →
      γ * ((l : ℝ) - k₀) ≤ K₀ →
    ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧ G ⊆ OmegaReg d γ ∧
      M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (4 * Real.exp (-γ⁻¹)) ∧
      ∀ ω ∈ G, Cutoff.LowerTailGood ω ∧ ∀ k ∈ Finset.Icc k₀ k₁, ∀ y ∈ cellIndex d k l,
        cubeError M m (latticePt k y) k (1 / 8) ω ≤ Θ ∧
        lldec2b_weight γ k m (cube (latticePt k y) k) ω ≠ ⊤ ∧
        d * (3 : ℝ) ^ (γ * k) * (lldec2b_weight γ k m (cube (latticePt k y) k) ω).toReal /
          sigmaBar M k ≤ Θ := by
  obtain ⟨CE, cE, hCE, hcE, hcE1, hmom⟩ := cubeError_eighth_moment_le d hd cstar hcstar
  obtain ⟨CW, hCW, hW⟩ := lldec2b_weight_tail
  obtain ⟨Ct, γt, hCt, hγt, -, htimes⟩ := lldec1a_times d cstar hcstar.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set A : ℝ := (1 + d * Real.log 3) * K₀ with hA
  set B : ℝ := A + 1 with hB
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hB1 : 1 ≤ B := le_add_of_nonneg_left
    (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hd0.le hlog3)) hK₀)
  have hB0 : 0 < B := one_pos.trans_le hB1
  set ΘE : ℝ := CE * Real.sqrt cE * Real.exp (B / cE) with hΘE
  set ΘW : ℝ := Real.exp 1 * CW * Real.sqrt B * (d * Ct) with hΘW
  set Θ : ℝ := max ΘE ΘW with hΘ
  have hΘW0 : 0 < ΘW := by
    have : 0 < CW := one_pos.trans_le hCW
    have := Real.sqrt_pos.2 hB0
    positivity
  have hΘ0 : 0 < Θ := hΘW0.trans_le (le_max_right _ _)
  refine ⟨Θ, min (min cE γt) (1 / 32), hΘ0.le, lt_min (lt_min hcE hγt) (by norm_num),
    min_le_right _ _, fun γ hγ hγle M hM hRot m l k₀ k₁ h01 h1l hlm hK ↦ ?_⟩
  have hγcE : γ ≤ cE := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγt' : γ ≤ γt := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ32 : γ ≤ 1 / 32 := hγle.trans (min_le_right _ _)
  have hMγ : M.gamma = γ := hM.1
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  set ζ : ℝ := Θ / (d * Ct * Real.sqrt γ) with hζ
  have hζ0 : 0 < ζ := div_pos hΘ0 (mul_pos (mul_pos hd0 hCt) hsq)
  set e : ℝ := Real.exp (-(B / γ)) with he
  -- the two tails of one cell
  have htailE (k : ℤ) (hk : k ≤ m) (z : Vec d) :
      M.P.toMeasure {ω | Θ < cubeError M m z k (1 / 8) ω} ≤ ENNReal.ofReal e := by
    set q : ℝ := cE / γ with hq
    have hq1 : 1 ≤ q := (one_le_div hγ).2 hγcE
    obtain ⟨hae, hLp⟩ := hmom γ hγ hγcE M hM hRot m z k hk q hq1 le_rfl
    have hqγ : q * γ = cE := div_mul_cancel₀ _ hγ.ne'
    rw [hqγ] at hLp
    have hX (ω : ℤ → ShellField d) : 0 ≤ cubeError M m z k (1 / 8) ω := by
      have : NeZero d := ⟨by omega⟩
      exact homogErrorS_nonneg (by norm_num) ..
    have h := lldec2b_markov M.P.toMeasure
      (g := fun ω ↦ ENNReal.ofReal (cubeError M m z k (1 / 8) ω))
      (zero_lt_one.trans_le hq1) (A := CE * Real.sqrt cE)
      (mul_nonneg (zero_le_one.trans hCE) (Real.sqrt_nonneg _)) hΘ0 (by
        refine le_trans (le_of_eq (eLpNorm_congr_enorm_ae hae.ennreal_ofReal.aestronglyMeasurable
          hae.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_))) hLp
        rw [Real.enorm_of_nonneg (hX ω)]
        rfl)
    refine le_trans (measure_mono fun ω (hω : Θ < _) ↦ ?_) (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · exact (ENNReal.ofReal_lt_ofReal_iff (hΘ0.trans hω)).2 hω
    have hr : CE * Real.sqrt cE / Θ ≤ Real.exp (-(B / cE)) := by
      rw [div_le_iff₀ hΘ0, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      exact le_max_left _ _
    refine (Real.rpow_le_rpow (div_nonneg (mul_nonneg (zero_le_one.trans hCE)
      (Real.sqrt_nonneg _)) hΘ0.le) hr (zero_le_one.trans hq1)).trans_eq ?_
    rw [← Real.exp_mul, he, hq]
    congr 1
    field_simp
  have htailW (k : ℤ) (x : Vec d) :
      M.P.toMeasure {ω | ENNReal.ofReal ζ < lldec2b_weight γ k m (cube x k) ω} ≤
        ENNReal.ofReal e := by
    set q : ℝ := B / γ with hq
    have hq1 : 1 ≤ q := (one_le_div hγ).2 (hγ32.trans (by linarith))
    have h := hW d M (by rw [hMγ]; linarith) k m x q ζ hq1 hζ0
    rw [hMγ] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : CW * Real.sqrt q / ζ ≤ Real.exp (-1) := by
      have e1 : CW * Real.sqrt q / ζ = CW * Real.sqrt B * (d * Ct) / Θ := by
        rw [hq, hζ, Real.sqrt_div hB0.le]
        field_simp
      rw [e1, div_le_iff₀ hΘ0, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      refine le_trans (le_of_eq ?_) (le_max_right ΘE ΘW)
      rw [hΘW]
      ring
    refine (Real.rpow_le_rpow (div_nonneg (mul_nonneg (zero_le_one.trans hCW)
      (Real.sqrt_nonneg _)) hζ0.le) hr (zero_le_one.trans hq1)).trans_eq ?_
    rw [← Real.exp_mul, he, hq, neg_one_mul]
  -- the event
  have : NeZero d := ⟨by omega⟩
  have hfin (k : ℤ) (hk : k ≤ l) : (cellIndex d k l).Finite := finite_cellIndex_of_le hk
  set I : ℤ → Finset (Fin d → ℤ) := fun k ↦
    if hk : k ≤ l then (hfin k hk).toFinset else ∅ with hIdef
  have hI (k : ℤ) (hk : k ≤ l) : (I k : Set (Fin d → ℤ)) = cellIndex d k l := by
    simp only [hIdef, dite_eq_left hk, Set.Finite.coe_toFinset]
  have hkl (k : ℤ) (hk : k ∈ Finset.Icc k₀ k₁) : k ≤ l := (Finset.mem_Icc.1 hk).2.trans h1l
  set Bad : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d) := fun k y ↦
    {ω | Θ < cubeError M m (latticePt k y) k (1 / 8) ω} ∪
      {ω | ENNReal.ofReal ζ < lldec2b_weight γ k m (cube (latticePt k y) k) ω} with hBad
  set U : Set (ℤ → ShellField d) := ⋃ k ∈ Finset.Icc k₀ k₁, ⋃ y ∈ I k, Bad k y with hU
  have hBadm (k : ℤ) (y : Fin d → ℤ) : MeasurableSet (Bad k y) := by
    refine (measurableSet_lt measurable_const ?_).union
      (measurableSet_lt measurable_const (lldec2b_measurable_weight _ _ _ _))
    exact Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) _ k m (by norm_num)
      (Annealed.sigmaBar M k).2
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ ↦ Finset.measurableSet_biUnion _ fun y _ ↦ hBadm k y
  have hreg : MeasurableSet (OmegaReg d γ) ∧ M.P.toMeasure (OmegaReg d γ) = 1 := by
    have h := ivbridge_regEvent_properties M hM hcstar.1
    rw [← hMγ]
    exact ⟨h.1, h.2.1⟩
  refine ⟨OmegaReg d γ ∩ Cutoff.lowerTailGoodSet d ∩ Uᶜ,
    (hreg.1.inter (Cutoff.measurableSet_lowerTailGoodSet d)).inter hUm.compl,
    fun ω h ↦ h.1.1, ?_, fun ω hω ↦ ⟨hω.1.2, fun k hk y hy ↦ ?_⟩⟩
  · have h0 : M.P.toMeasure (OmegaReg d γ)ᶜ = 0 :=
      mem_ae_iff.1 ((mem_ae_iff_prob_eq_one hreg.1).2 hreg.2)
    have h0' : M.P.toMeasure (Cutoff.lowerTailGoodSet d)ᶜ = 0 :=
      ae_iff.1 (Cutoff.ae_lowerTailGood M)
    have hone (k : ℤ) (hk : k ∈ Finset.Icc k₀ k₁) (y : Fin d → ℤ) :
        M.P.toMeasure (Bad k y) ≤ ENNReal.ofReal (2 * e) := by
      rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact (measure_union_le _ _).trans
        (add_le_add (htailE k ((hkl k hk).trans hlm) _) (htailW k _))
    have hUb : M.P.toMeasure U ≤
        ENNReal.ofReal (2 * e * ∑ k ∈ Finset.Icc k₀ k₁, ((I k).card : ℝ)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ ↦
        hone k hk y).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (2 * e), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    have hsub : (OmegaReg d γ ∩ Cutoff.lowerTailGoodSet d ∩ Uᶜ)ᶜ ⊆
        (OmegaReg d γ)ᶜ ∪ (Cutoff.lowerTailGoodSet d)ᶜ ∪ U := by
      rw [Set.compl_inter, Set.compl_inter, compl_compl]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [measure_union_null h0 h0', zero_add]
    refine hUb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard := lldec2b_card h01 h1l I hI
    have hAγ : (1 + d * Real.log 3) * ((l : ℝ) - k₀) ≤ A / γ := by
      rw [le_div_iff₀ hγ, mul_assoc, mul_comm ((l : ℝ) - k₀)]
      exact mul_le_mul_of_nonneg_left hK (add_nonneg zero_le_one (mul_nonneg hd0.le hlog3))
    have hfin' : e * Real.exp (A / γ) = Real.exp (-γ⁻¹) := by
      rw [he, ← Real.exp_add, hB]
      congr 1
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_left (hcard.trans (Real.exp_le_exp.2 hAγ))
      (by positivity)).trans ?_
    rw [mul_assoc, hfin']
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  · have hyI : y ∈ I k := Finset.mem_coe.1 (by rw [hI k (hkl k hk)]; exact hy)
    have hnot : ω ∉ Bad k y := fun h ↦ hω.2 (Set.mem_biUnion hk (Set.mem_biUnion hyI h))
    rw [hBad] at hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    obtain ⟨hE, hWk⟩ := hnot
    refine ⟨hE, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWk, ?_⟩
    have hWr := ENNReal.toReal_le_of_le_ofReal hζ0.le hWk
    have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
    have ht := (htimes γ M hM hγt' k k le_rfl).2.2
    have h3 : 0 ≤ (3 : ℝ) ^ (γ * k) := Real.rpow_nonneg zero_le_three _
    calc _ = d * ((sigmaBar M k)⁻¹ * (3 : ℝ) ^ (γ * k)) *
          (lldec2b_weight γ k m (cube (latticePt k y) k) ω).toReal := by ring
      _ ≤ d * (Ct * Real.sqrt γ) * ζ :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht hd0.le) hWr ENNReal.toReal_nonneg (by positivity)
      _ = Θ := by
        rw [hζ]
        field_simp

end LagrangianIntermittency.Decay
