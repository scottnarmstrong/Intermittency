module

public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Prelim.Count.IntervalTail
import AnomalousScaling.Prelim.CountGeo.Family

/-! # The unrotated excess-count tail, AZ 05:286–289 -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem count_excess_lattice_cover (z : Vec d) {l₁ l₂ : ℤ} (h₁₂ : l₁ ≤ l₂) (n : ℕ) :
    ∃ F : Finset (Fin d → ℤ),
      (F.card : ℝ) ≤ (3 : ℝ) ^ d * (3 : ℝ) ^ ((d : ℤ) * (l₂ - l₁)) *
        Real.exp ((d : ℝ) * Real.log 3 * ((n : ℝ) + 1)) ∧
      ∀ p : Fin d → ℤ,
        (3 : ℝ) ^ (l₁ - (n : ℤ) - 1) • (fun i ↦ (p i : ℝ)) ∈ cube z l₂ → p ∈ F := by
  let k := l₁ - (n : ℤ) - 1
  let m := (l₂ - k).toNat
  let N := (3 : ℕ) ^ m
  have hk : k ≤ l₂ := by dsimp [k]; omega
  have hm : (m : ℤ) = l₂ - k := Int.toNat_of_nonneg (sub_nonneg.2 hk)
  have he : (3 : ℝ) ^ k * (N : ℝ) = (3 : ℝ) ^ l₂ := by
    rw [show (N : ℝ) = (3 : ℝ) ^ m by dsimp only [N]; push_cast; rfl,
      ← zpow_natCast, ← zpow_add₀ three_pos.ne', hm]
    congr 1
    omega
  obtain ⟨F, hF, hcover⟩ := exists_finset_lattice_near (0 : Vec d) z (zpow_pos three_pos k) N
  refine ⟨F, ?_, ?_⟩
  · rw [hF]
    push_cast
    have hN : (1 : ℝ) ≤ N := by
      exact_mod_cast (one_le_pow₀ (show (1 : ℕ) ≤ 3 by decide) : 1 ≤ (3 : ℕ) ^ m)
    calc
      _ ≤ (3 * (N : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith only [hN]) _
      _ = (3 : ℝ) ^ d * ((3 : ℝ) ^ m) ^ d := by rw [mul_pow]; congr 1; dsimp only [N]; push_cast; rfl
      _ = _ := by
        rw [← pow_mul, ← zpow_natCast (3 : ℝ) (m * d), Nat.cast_mul, hm, ← Real.rpow_intCast, ← Real.rpow_intCast
          (3 : ℝ) ((d : ℤ) * (l₂ - l₁))]
        push_cast
        rw [show Real.exp ((d : ℝ) * Real.log 3 * ((n : ℝ) + 1)) =
            (3 : ℝ) ^ ((d : ℝ) * ((n : ℝ) + 1)) by
          rw [Real.rpow_def_of_pos three_pos]
          congr 1
          ring, mul_assoc, ← Real.rpow_add three_pos]
        congr 2
        dsimp only [k]
        push_cast
        ring
  · intro p hp
    apply hcover p
    rw [zero_add, he]
    have h := mem_cube_iff_norm_sub_lt.1 hp
    exact h.le.trans (half_le_self (zpow_nonneg three_pos.le _))

/-- The probability of a window excess count above t. The larger density
constant absorbs the lattice cardinality in the sum over starting scales. -/
theorem pre_count_excess_tail (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar ε : ℝ)
    (hcstar : 0 < cstar) (hε : 0 < ε) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
      ∀ (T : Finset ℤ) (l₁ l₂ m : ℤ), l₁ ≤ l₂ → l₁ ≤ m →
      ∀ (z : Vec d) (Z : Set (Vec d)), Z ⊆ cube z l₂ →
      ∀ (ϑ : ℝ), ϑ ∈ Set.Icc (C * γ) 1 →
      ∀ (ε' : ℤ → ℝ), (∀ l ≤ l₁, ε ≤ ε' l) →
      ∀ t : ℝ, 0 ≤ t →
        M.P.toMeasure {ω | ENNReal.ofReal t < badScaleCount M.nu (sigmaBar M) T
          1 ω l₁ m Z ϑ ε'} ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((d : ℤ) * (l₂ - l₁)) * Real.exp (-t / (C * γ))) := by
  classical
  obtain ⟨K, δ, hK, hδ, hwindow⟩ := pre_count_interval_tail d hd cstar ε hcstar hε
  let r := Real.exp (-1)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  let A := 2 * (3 : ℝ) ^ d
  let C := max (K * (1 + (d : ℝ) * Real.log 3)) (A / (1 - r))
  have hK₀ := zero_lt_one.trans_le hK
  have hlog : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hKC : K ≤ C := (le_mul_of_one_le_right hK₀.le (by linarith only [hlog])).trans (le_max_left ..)
  have hC : 1 ≤ C := hK.trans hKC
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro γ M hM hR hγ₀ T l₁ l₂ m h₁₂ h₁m z Z hZ ϑ hϑ ε' hε' t ht
  have hγ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hKγ : 0 < K * γ := mul_pos hK₀ hγ
  have hCγ : 0 < C * γ := mul_pos (zero_lt_one.trans_le hC) hγ
  have hden : 1 + (d : ℝ) * Real.log 3 ≤ ϑ / (K * γ) := by
    rw [le_div_iff₀ hKγ]
    calc
      _ = (K * (1 + (d : ℝ) * Real.log 3)) * γ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_left ..) hγ.le).trans hϑ.1
  let D := (3 : ℝ) ^ ((d : ℤ) * (l₂ - l₁))
  choose F hF hcover using fun n ↦ count_excess_lattice_cover (d := d) z h₁₂ n
  let u (n : ℕ) : ℝ := ϑ + t / ((n : ℝ) + 1)
  let y (n : ℕ) (p : Fin d → ℤ) : Vec d :=
    (3 : ℝ) ^ (l₁ - (n : ℤ) - 1) • (fun i ↦ (p i : ℝ))
  let E (n : ℕ) (p : Fin d → ℤ) :=
    {ω : ℤ → ShellField d | u n * ((n : ℝ) + 1) <
      ((Finset.Icc (0 : ℤ) (n : ℤ)).filter fun k ↦
        ∃ m' ≥ l₁ - (n : ℤ) + k,
          ε < pathError M.nu (sigmaBar M) T 1 ω (y n p) (l₁ - (n : ℤ) + k) m').card}
  have hu (n : ℕ) : u n * ((n : ℝ) + 1) = ϑ * ((n : ℝ) + 1) + t := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp only [u]
    rw [add_mul, div_mul_cancel₀ _ h.ne']
  have hE (n : ℕ) (p : Fin d → ℤ) :
      M.P.toMeasure (E n p) ≤ ENNReal.ofReal (2 * Real.exp (-(ϑ * ((n : ℝ) + 1) + t) / (K * γ))) := by
    by_cases hn : u n ≤ 1
    · have hKn : K * γ ≤ u n := (mul_le_mul_of_nonneg_right hKC hγ.le).trans
        (hϑ.1.trans (le_add_of_nonneg_right (div_nonneg ht (by positivity))))
      have h := hwindow γ M hM hR hγ₀ T (y n p) (l₁ - (n : ℤ)) n (u n) ⟨hKn, hn⟩
      simpa only [E, hu] using h
    · have hempty : E n p = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ ?_
        have hI : ((Finset.Icc (0 : ℤ) (n : ℤ)).card : ℝ) = (n : ℝ) + 1 := by simp
        have hle : (n : ℝ) + 1 ≤ u n * ((n : ℝ) + 1) :=
          le_mul_of_one_le_left (by positivity) (le_of_lt (lt_of_not_ge hn))
        change u n * ((n : ℝ) + 1) < _ at hω
        exact (not_lt_of_ge ((by exact_mod_cast Finset.card_filter_le _ _ :
          _ ≤ ((Finset.Icc (0 : ℤ) (n : ℤ)).card : ℝ)).trans (hI.le.trans hle))) hω
      rw [hempty, measure_empty]
      exact zero_le
  have hsubset : {ω | ENNReal.ofReal t < badScaleCount M.nu (sigmaBar M) T 1 ω l₁ m Z ϑ ε'} ⊆
      ⋃ n : ℕ, ⋃ p ∈ F n, E n p := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, badScaleCount, lt_iSup_iff] at hω
    obtain ⟨l₀, hl₀, p, hp, hbad⟩ := hω
    let n := (l₁ - l₀).toNat
    have hn : (n : ℤ) = l₁ - l₀ := Int.toNat_of_nonneg (sub_nonneg.2 hl₀)
    have h₀ : l₁ - (n : ℤ) = l₀ := by omega
    have hy : y n p = (3 : ℝ) ^ (l₀ - 1) • fun i ↦ (p i : ℝ) := by dsimp [y]; rw [h₀]
    have hpy : y n p ∈ Z := by rw [hy]; exact hp
    have hpF : p ∈ F n := hcover n p (hZ hpy)
    refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion₂.2 ⟨p, hpF, ?_⟩⟩
    let I := (Finset.Icc l₀ l₁).filter (fun l ↦ ε' l < pathError M.nu (sigmaBar M)
      T 1 ω (y n p) l m)
    let J := (Finset.Icc (0 : ℤ) (n : ℤ)).filter fun k ↦ ∃ m' ≥ l₁ - (n : ℤ) + k,
      ε < pathError M.nu (sigmaBar M) T 1 ω (y n p) (l₁ - (n : ℤ) + k) m'
    have hcard : I.card ≤ J.card := by
      apply Finset.card_le_card_of_injOn (fun l ↦ l - l₀)
      · intro l hl
        obtain ⟨hI, he⟩ := Finset.mem_filter.1 hl
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.1 hI
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
        · change 0 ≤ l - l₀; omega
        · change l - l₀ ≤ (n : ℤ); omega
        · have heq : l₁ - (n : ℤ) + (l - l₀) = l := by omega
          change ∃ m' ≥ l₁ - (n : ℤ) + (l - l₀),
            ε < pathError M.nu (sigmaBar M) T 1 ω (y n p) (l₁ - (n : ℤ) + (l - l₀)) m'
          rw [heq]
          exact ⟨m, hhi.trans h₁m, (hε' l hhi).trans_lt he⟩
      · intro a _ b _ hab
        dsimp only at hab
        omega
    have hlen : (l₁ : ℝ) - l₀ + 1 = (n : ℝ) + 1 := by
      have hh : (l₁ : ℝ) - l₀ = n := by exact_mod_cast hn.symm
      rw [hh]
    have ht' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hbad
    rw [← hy, hlen] at ht'
    change u n * ((n : ℝ) + 1) < (J.card : ℝ)
    rw [hu n]
    have hh : (I.card : ℝ) ≤ J.card := by exact_mod_cast hcard
    change t < (I.card : ℝ) - ϑ * ((n : ℝ) + 1) at ht'
    linarith only [ht', hh]
  have hsum (n : ℕ) : M.P.toMeasure (⋃ p ∈ F n, E n p) ≤
      ENNReal.ofReal (A * D * Real.exp (-t / (K * γ)) * r ^ n) := by
    calc
      _ ≤ ∑ p ∈ F n, M.P.toMeasure (E n p) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ F n, ENNReal.ofReal (2 * Real.exp (-(ϑ * ((n : ℝ) + 1) + t) / (K * γ))) :=
        Finset.sum_le_sum fun p _ ↦ hE n p
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right (hF n) (by positivity)).trans ?_
        have he : Real.exp ((d : ℝ) * Real.log 3 * ((n : ℝ) + 1)) *
            Real.exp (-(ϑ * ((n : ℝ) + 1) + t) / (K * γ)) ≤
            Real.exp (-t / (K * γ)) * r ^ n := by
          rw [← Real.exp_add, show r ^ n = Real.exp (-(n : ℝ)) by
            dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_right hden (show 0 ≤ (n : ℝ) + 1 by positivity)
          rw [show -(ϑ * ((n : ℝ) + 1) + t) / (K * γ) =
              -(ϑ / (K * γ) * ((n : ℝ) + 1)) + -t / (K * γ) by ring]
          linarith only [h]
        change (3 : ℝ) ^ d * D * _ * _ ≤ _
        have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ A * D by dsimp [A, D]; positivity)
        calc
          _ = A * D * (_ * _) := by dsimp only [A]; ring
          _ ≤ A * D * (Real.exp (-t / (K * γ)) * r ^ n) := hh
          _ = _ := by ring
  refine (((measure_mono hsubset).trans (measure_iUnion_le _)).trans (ENNReal.tsum_le_tsum hsum)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [A, D]; positivity)
    ((summable_geometric_of_lt_one hr.le hr₁).mul_left _), tsum_mul_left,
    tsum_geometric_of_lt_one hr.le hr₁]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (A / (1 - r)) * D * Real.exp (-t / (K * γ)) := by ring
    _ ≤ _ := by
      have he : -t / (K * γ) ≤ -t / (C * γ) := by
        rw [neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left ht hKγ (mul_le_mul_of_nonneg_right hKC hγ.le))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by dsimp [D]; positivity))
        (Real.exp_le_exp.2 he) (Real.exp_pos _).le
        (mul_nonneg (zero_le_one.trans hC) (show 0 ≤ D by dsimp [D]; positivity))

end AnomalousScaling
