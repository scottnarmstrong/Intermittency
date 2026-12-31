module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Model.Core.Model
import AnomalousScaling.Prelim.Count.IntervalTail
import AnomalousScaling.Prelim.Count.ExcessTail
import AnomalousScaling.Prelim.Count.ExcessMoment
import AnomalousScaling.Prelim.Count.PathLaw

/-! # The count of bad scales, AZ 05:219–234 -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

theorem count_interval_card (a b : ℤ) (hab : a ≤ b) (P : ℤ → Prop) [DecidablePred P] :
    ((Finset.Icc a b).filter P).card =
      ((Finset.Icc (0 : ℤ) ((b - a).toNat : ℤ)).filter (fun k ↦ P (a + k))).card := by
  let e : ℤ ↪ ℤ := (Equiv.addLeft a).toEmbedding
  have hn := Int.toNat_of_nonneg (sub_nonneg.2 hab)
  have he : (((Finset.Icc (0 : ℤ) ((b - a).toNat : ℤ)).filter (fun k ↦ P (a + k))).map e) =
      (Finset.Icc a b).filter P := by
    ext k
    rw [Finset.mem_map, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, hjk⟩
      change a + j = k at hjk
      obtain ⟨hj, hp⟩ := Finset.mem_filter.1 hj
      obtain ⟨hj₀, hj₁⟩ := Finset.mem_Icc.1 hj
      exact ⟨⟨by omega, by omega⟩, hjk ▸ hp⟩
    · rintro ⟨⟨hk₀, hk₁⟩, hp⟩
      have heq : a + (k - a) = k := by omega
      exact ⟨k - a, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        heq.symm ▸ hp⟩, heq⟩
  rw [← he, Finset.card_map]

open Classical in
theorem count_bad_interval_measurable (M : ABKModel d) (ε : ℝ)
    (T : Finset ℤ) (x : Vec d) (I : Finset ℤ) (v : ℝ)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    MeasurableSet {ω | v < ((I.filter fun l ↦
      ∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T R ω x l m).card : ℝ)} := by
  classical
  refine measurableSet_lt measurable_const ?_
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.measurable_fun_sum _ fun l _ ↦ Measurable.ite ?_ measurable_const measurable_const
  have hm (m : ℤ) : MeasurableSet {ω | ε < pathError M.nu (sigmaBar M) T R ω x l m} :=
    measurableSet_lt measurable_const
      (measurable_pathError M.nu_pos (sigmaBar M) T hR x l m (Annealed.sigmaBar M l).2)
  have he : {ω : ℤ → ShellField d | ∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T R ω x l m} =
      ⋃ m : ℤ, ⋃ _ : l ≤ m, {ω | ε < pathError M.nu (sigmaBar M) T R ω x l m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hm m

open Classical in
/-- **AZ `l.pre.count`.** The count tails and exponential moment hold
uniformly in the marked scales, the density and the rotation.
The empty marked set gives the fixed-centre clause. -/
theorem pre_count (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar ε : ℝ)
    (hcstar : 0 < cstar) (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (T : Finset ℤ) (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      (∀ (x : Vec d) (a b : ℤ), a ≤ b → ∀ ϑ ∈ Set.Icc (C * γ) 1,
        M.P.toMeasure {ω | ϑ * ((b : ℝ) - a + 1) <
          ((Finset.Icc a b).filter fun l ↦
            ∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T R ω x l m).card} ≤
          ENNReal.ofReal (2 * Real.exp (-(ϑ * ((b : ℝ) - a + 1)) / (C * γ)))) ∧
      (∀ (l₁ l₂ m : ℤ), l₁ ≤ l₂ → l₁ ≤ m →
        ∀ (z : Vec d) (Z : Set (Vec d)), Z ⊆ cube z l₂ →
        ∀ ϑ ∈ Set.Icc (C * γ) 1, ∀ (ε' : ℤ → ℝ), (∀ l ≤ l₁, ε ≤ ε' l) →
        let X := fun ω ↦ badScaleCount M.nu (sigmaBar M) T R ω l₁ m Z ϑ ε'
        (∀ t : ℝ, 0 ≤ t → M.P.toMeasure {ω | ENNReal.ofReal t < X ω} ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℤ) * (l₂ - l₁)) * Real.exp (-t / (C * γ)))) ∧
        (∀ᵐ ω ∂M.P.toMeasure, X ω ≠ ∞) ∧
        ∀ q ∈ Set.Icc 0 (C * γ)⁻¹,
          Integrable (fun ω ↦ Real.exp (q * (X ω).toReal)) M.P.toMeasure ∧
            ∫ ω, Real.exp (q * (X ω).toReal) ∂M.P.toMeasure ≤
              1 + C * (3 : ℝ) ^ ((d : ℤ) * (l₂ - l₁)) * q * γ) := by
  classical
  obtain ⟨Cₐ, δₐ, hCₐ, hδₐ, ha⟩ := pre_count_interval_tail d hd cstar ε hcstar hε.1
  obtain ⟨Cᵦ, δᵦ, hCᵦ, hδᵦ, hb⟩ := pre_count_excess_tail d hd cstar ε hcstar hε.1
  let C := max Cₐ (2 * Cᵦ ^ 2)
  have hCₐC : Cₐ ≤ C := le_max_left ..
  have hCᵦC' : 2 * Cᵦ ^ 2 ≤ C := le_max_right ..
  have hCᵦC : Cᵦ ≤ C := (show Cᵦ ≤ 2 * Cᵦ ^ 2 by
    nlinarith only [hCᵦ, sq_nonneg (Cᵦ - 1)]).trans hCᵦC'
  have hC : 1 ≤ C := hCₐ.trans hCₐC
  refine ⟨C, min δₐ δᵦ, hC, lt_min hδₐ hδᵦ, ?_⟩
  intro γ M hM hrot hγ₀ T R hR
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hCγ : 0 < C * γ := mul_pos (zero_lt_one.trans_le hC) hγ
  have hCₐγ : 0 < Cₐ * γ := mul_pos (zero_lt_one.trans_le hCₐ) hγ
  have hCᵦγ : 0 < Cᵦ * γ := mul_pos (zero_lt_one.trans_le hCᵦ) hγ
  have hσ (l : ℤ) : 0 < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hI : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hmap (S : Set (ℤ → ShellField d)) (hS : MeasurableSet S) :
      M.P.toMeasure (envPull R 0 ⁻¹' S) = M.P.toMeasure S := by
    rw [← Measure.map_apply (measurable_envPull R 0) hS, map_envPull M hrot hR]
  constructor
  · intro x a b hab ϑ hϑ
    let n := (b - a).toNat
    let I := Finset.Icc a b
    let S := {ω : ℤ → ShellField d | ϑ * ((b : ℝ) - a + 1) <
      ((I.filter fun l ↦ ∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T 1 ω x l m).card : ℝ)}
    have hS : MeasurableSet S := count_bad_interval_measurable M ε T x I _ hI
    have he : {ω | ϑ * ((b : ℝ) - a + 1) <
        ((I.filter fun l ↦ ∃ m ≥ l, ε < pathError M.nu (sigmaBar M) T R ω x l m).card : ℝ)}
        = envPull R 0 ⁻¹' S := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S,
        pathError_rotation_pullback hR M.nu (sigmaBar M) T]
    rw [he, hmap S hS]
    have hn' : (b : ℝ) - a + 1 = (n : ℝ) + 1 := by
      have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.2 hab)
      exact_mod_cast congrArg (· + 1) hn.symm
    have hϑₐ : ϑ ∈ Set.Icc (Cₐ * γ) 1 :=
      ⟨(mul_le_mul_of_nonneg_right hCₐC hγ.le).trans hϑ.1, hϑ.2⟩
    have h := ha γ M hM hrot (hγ₀.trans (min_le_left ..)) T x a n ϑ hϑₐ
    have h' : M.P.toMeasure S ≤
        ENNReal.ofReal (2 * Real.exp (-(ϑ * ((b : ℝ) - a + 1)) / (Cₐ * γ))) := by
      simpa only [S, I, hn', count_interval_card a b hab] using h
    refine h'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)))
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left
      (mul_nonneg (hCγ.le.trans hϑ.1) (by rw [hn']; positivity))
      hCₐγ (mul_le_mul_of_nonneg_right hCₐC hγ.le))
  · intro l₁ l₂ m h₁₂ h₁m z Z hZ ϑ hϑ ε' hε' X
    let X₀ := fun ω ↦ badScaleCount M.nu (sigmaBar M) T 1 ω l₁ m Z ϑ ε'
    let D := (3 : ℝ) ^ ((d : ℤ) * (l₂ - l₁))
    have hD : 0 ≤ D := zpow_nonneg three_pos.le _
    have hX₀ : Measurable X₀ := measurable_badScaleCount M.nu_pos (sigmaBar M) hσ T hI l₁ m Z ϑ ε'
    have hX : Measurable X := measurable_badScaleCount M.nu_pos (sigmaBar M) hσ T hR l₁ m Z ϑ ε'
    have he (ω : ℤ → ShellField d) : X ω = X₀ (envPull R 0 ω) := by
      dsimp only [X, X₀, badScaleCount]
      simp only [pathError_rotation_pullback hR M.nu (sigmaBar M) T]
    have hϑᵦ : ϑ ∈ Set.Icc (Cᵦ * γ) 1 :=
      ⟨(mul_le_mul_of_nonneg_right hCᵦC hγ.le).trans hϑ.1, hϑ.2⟩
    have htail (t : ℝ) (ht : 0 ≤ t) :
        M.P.toMeasure {ω | ENNReal.ofReal t < X ω} ≤
          ENNReal.ofReal (Cᵦ * D * Real.exp (-t / (Cᵦ * γ))) := by
      simp only [he]
      change M.P.toMeasure (envPull R 0 ⁻¹' {ω | ENNReal.ofReal t < X₀ ω}) ≤ _
      rw [hmap _ (measurableSet_lt measurable_const hX₀)]
      exact hb γ M hM hrot (hγ₀.trans (min_le_right ..)) T l₁ l₂ m h₁₂ h₁m z Z hZ ϑ hϑᵦ ε' hε' t ht
    obtain ⟨hfinite, hmoment⟩ := pre_count_exponential_moment hX
      (mul_nonneg (zero_le_one.trans hCᵦ) hD) hCᵦγ htail
    refine ⟨fun t ht ↦ (htail t ht).trans (ENNReal.ofReal_le_ofReal ?_), hfinite, ?_⟩
    · exact mul_le_mul (mul_le_mul_of_nonneg_right hCᵦC hD)
        (Real.exp_le_exp.2 (by
          rw [neg_div, neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left ht hCᵦγ
            (mul_le_mul_of_nonneg_right hCᵦC hγ.le))))
        (Real.exp_pos _).le (mul_nonneg (zero_le_one.trans hC) hD)
    · intro q hq
      have h₂ : 2 * Cᵦ ≤ C := (show 2 * Cᵦ ≤ 2 * Cᵦ ^ 2 by
        nlinarith only [hCᵦ, sq_nonneg (Cᵦ - 1)]).trans hCᵦC'
      have hq' := hq.2.trans (inv_anti₀ (by positivity : 0 < 2 * (Cᵦ * γ))
        (show 2 * (Cᵦ * γ) ≤ C * γ by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h₂ hγ.le))
      have hq₀ : 0 ≤ q := hq.1
      obtain ⟨hint, h⟩ := hmoment q hq₀ hq'
      refine ⟨hint, h.trans ?_⟩
      calc
        _ = 1 + (2 * Cᵦ ^ 2) * D * q * γ := by ring
        _ ≤ _ := by gcongr

end AnomalousScaling
