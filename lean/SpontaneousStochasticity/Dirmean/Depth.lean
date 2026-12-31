module

public import SpontaneousStochasticity.Interfaces.Dirmean
import SpontaneousStochasticity.Fixed.DepthCharacterization
import SpontaneousStochasticity.Fixed.ExcessIteration

/-! # The finite depth used for the Dirichlet energy estimate -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization Filter
open Interfaces.Dirmean Interfaces.Fixed
open scoped Topology

/-- The depth in the Dirichlet estimate is the same least extended depth as
in the fixed-cutoff argument. This is a characterization on the given
coefficient family, including samples of infinite depth. -/
theorem dirichletFixedCutoffDepthExistsUnique : dirichletFixedCutoffDepthExistsUniqueStmt := by
  intro d hd m α δ σ _ _ a z ω
  let η := fun j => Interfaces.Defect.fixedCutoffDefect a σ j z ω
  have h := Fixed.fixedCutoffDepth_isLeast m α δ η
  exact ⟨Fixed.fixedCutoffDepth m α δ η, h, fun _ h' => h'.unique h⟩

/-- Choose the step and the tolerance so that the affine excess coefficient
in sections/05-contraction.tex:424 is at most one half. -/
theorem exists_dirichlet_excess_threshold (d : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ (b : ℕ) (ηaff : ℝ), 3 ≤ b ∧ 0 < ηaff ∧ ηaff ≤ 1 ∧
      ∀ η : ℝ, η ≤ ηaff →
        C * (3 : ℝ) ^ (-(b : ℤ)) +
          C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ)) * η ≤ 1 / 2 := by
  obtain ⟨b, hb, hstep⟩ := Fixed.exists_fixed_excess_step C
  let K := C * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  have hK : 0 < K := by dsimp only [K]; positivity
  let ηaff := min 1 (1 / (4 * K))
  have ht : ηaff ≤ 1 / (4 * K) := min_le_right _ _
  refine ⟨b, ηaff, hb, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro η hη
  have hmul := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp (hη.trans ht)
  change C * (3 : ℝ) ^ (-(b : ℤ)) + K * η ≤ _
  linarith only [hmul, hstep]

/-- At a finite depth, the deterministic shift makes every subsequent
defect small, with geometric decay relative to the shifted depth. -/
theorem exists_dirichlet_shifted_depth_decay {d : ℕ} [NeZero d] {α δ ηaff : ℝ}
    (hα : 0 < α) (_hδ : 0 < δ) (hηaff : 0 < ηaff) :
    ∃ b0 : ℕ, δ * (3 : ℝ) ^ (-α * (b0 : ℝ)) ≤ ηaff ∧
      ∀ (a : ShellSequence d → Homogenization.Book.Ch02.TriadicCoeffFamily d)
        (σ : Set.Ioi (0 : ℝ)) (m : ℤ) (z : Vec d) (ω : ShellSequence d) (X0 : ℕ),
      isFixedCutoffDepth a σ m α δ z ω X0 →
      ∀ j : ℤ, m + (X0 : ℤ) + b0 ≤ j →
        Interfaces.Defect.fixedCutoffDefect a σ j z ω ≤
          ηaff * (3 : ℝ) ^ (-α * ((j - m - ((X0 + b0 : ℕ) : ℤ) : ℤ) : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ => (3 : ℝ) ^ (-α * (n : ℝ))) atTop (𝓝 0) := by
    have hbase := Real.rpow_lt_one_of_one_lt_of_neg
      (show (1 : ℝ) < 3 by norm_num) (neg_lt_zero.mpr hα)
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase).congr fun n => ?_
    rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hlim := (tendsto_const_nhds (x := δ)).mul hpow
  rw [mul_zero] at hlim
  obtain ⟨b0, hb0⟩ := (hlim.eventually_le_const hηaff).exists
  refine ⟨b0, hb0, ?_⟩
  intro a σ m z ω X0 hX j hj
  have hmem := hX.1
  rcases hmem with he | ⟨l, hl, htest⟩
  · exact (ENat.natCast_ne_top X0 (Set.mem_singleton_iff.mp he)).elim
  have hl' : X0 = l := Nat.cast_injective (R := ℕ∞) hl
  subst l
  let t : ℝ := ((j - m - ((X0 + b0 : ℕ) : ℤ) : ℤ) : ℝ)
  have heq : ((j - m : ℤ) : ℝ) = (X0 : ℝ) + (b0 : ℝ) + t := by
    dsimp only [t]
    push_cast
    ring
  calc
    _ ≤ δ * (3 : ℝ) ^ (-α * ((j - m : ℤ) : ℝ)) := htest j (by omega)
    _ = (δ * (3 : ℝ) ^ (-α * (b0 : ℝ))) * (3 : ℝ) ^ (-α * ((X0 : ℝ) + t)) := by
      rw [heq, show -α * ((X0 : ℝ) + (b0 : ℝ) + t) =
        -α * (b0 : ℝ) + -α * ((X0 : ℝ) + t) by ring, Real.rpow_add (by norm_num)]
      ring
    _ ≤ ηaff * (3 : ℝ) ^ (-α * ((X0 : ℝ) + t)) :=
      mul_le_mul_of_nonneg_right hb0 (by positivity)
    _ ≤ ηaff * (3 : ℝ) ^ (-α * t) := by
      apply mul_le_mul_of_nonneg_left _ hηaff.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg X0)
      linarith only [h, mul_add (-α) (X0 : ℝ) t]

end SpontaneousStochasticity.Dirmean
