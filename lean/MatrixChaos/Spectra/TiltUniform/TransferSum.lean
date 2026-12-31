module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Transfer of summable bad mass from the nets to all tilts (`12-spectra.tex:163`). -/

public section

open Set Filter
open scoped ENNReal

namespace MatrixChaos.Spectra

private theorem tiltBadMass_tsum_ne_top_of_eventually_le {F G : ℕ → ℝ≥0∞}
    (hF : ∀ n, F n ≠ ⊤) (hG : (∑' n, G n) ≠ ⊤)
    (hFG : ∀ᶠ n in atTop, F n ≤ G n) : (∑' n, F n) ≠ ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hFG
  let B (n : ℕ) := if n < N then F n else 0
  have hB (n : ℕ) : B n ≤ F n := by
    dsimp only [B]
    split <;> simp
  have hFB (n : ℕ) : F n ≤ G n + B n := by
    by_cases hn : n < N
    · rw [show B n = F n by exact ite_eq_left hn]
      exact le_add_left le_rfl
    · refine (hN n (Nat.le_of_not_gt hn)).trans ?_
      exact le_add_right le_rfl
  have hfinite : (∑' n, B n) ≠ ⊤ := by
    have hex : (∑' n, B n) = ∑ n ∈ Finset.range N, B n :=
      tsum_eq_sum (s := Finset.range N) fun n hn =>
        ite_eq_right (fun h => hn (Finset.mem_range.mpr h))
    rw [hex]
    exact ENNReal.sum_ne_top.2 fun n _ => ne_top_of_le_ne_top (hF n) (hB n)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFB)
  rw [ENNReal.tsum_add]
  exact ENNReal.add_ne_top.mpr ⟨hG, hfinite⟩

/-- After comparing the badness tests at tolerances `δ` and `δ/2`, the net sum and the
summable errors bound the bad mass at every tilt. Finite prefix terms are included. -/
theorem tsum_tiltBadMass_ne_top_of_net_comparison {Θ ι : Type*} [PseudoMetricSpace Θ]
    {K : Set Θ} {r : ℕ → ℝ} (T : ℕ → Finset Θ)
    (hnet : ∀ n θ, θ ∈ K → ∃ θ' ∈ T n, dist θ θ' ≤ r n)
    (Q : ℕ → Finset ι) (m : ℕ → Θ → ι → ℝ≥0∞)
    (hm : ∀ n θ i, θ ∈ K → i ∈ Q n → m n θ i ≠ ⊤)
    (bad badNet : ℕ → Θ → ι → Prop)
    (E : ℕ → ι → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hcomp : ∀ᶠ n in atTop, ∀ θ ∈ K, ∀ θ' ∈ T n, dist θ θ' ≤ r n →
      ∀ i ∈ Q n, bad n θ i →
        badNet n θ' i ∧ m n θ i ≤ C * m n θ' i + E n i) :
    let sumBad (p : ℕ → Θ → ι → Prop) (n : ℕ) (θ : Θ) :=
      ∑ i ∈ Q n, (Set.indicator {i | p n θ i} (m n θ)) i
    (∑' n, ∑ θ ∈ T n, sumBad badNet n θ) ≠ ⊤ →
    (∑' n, ∑ i ∈ Q n, E n i) ≠ ⊤ →
    ∀ θ ∈ K, (∑' n, sumBad bad n θ) ≠ ⊤ := by
  classical
  intro sumBad hMass hE θ hθ
  let G n := ∑ θ' ∈ T n, sumBad badNet n θ'
  let H n := ∑ i ∈ Q n, E n i
  have hfinite (n : ℕ) : sumBad bad n θ ≠ ⊤ := ENNReal.sum_ne_top.2 fun i hi => by
    by_cases h : bad n θ i
    · rw [indicator_of_mem (show i ∈ {i | bad n θ i} from h)]
      exact hm n θ i hθ hi
    · rw [indicator_of_notMem (show i ∉ {i | bad n θ i} from h)]
      exact ENNReal.zero_ne_top
  have hterm : ∀ᶠ n in atTop, sumBad bad n θ ≤ C * G n + H n := by
    filter_upwards [hcomp] with n hn
    obtain ⟨θ', hθ', hdist⟩ := hnet n θ hθ
    have hcomp' := hn θ hθ θ' hθ' hdist
    calc
      _ ≤ C * sumBad badNet n θ' + H n := by
        dsimp only [sumBad, H]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : bad n θ i
        · have hh := hcomp' i hi h
          rw [indicator_of_mem (show i ∈ {i | bad n θ i} from h),
            indicator_of_mem (show i ∈ {i | badNet n θ' i} from hh.1)]
          exact hh.2
        · rw [indicator_of_notMem (show i ∉ {i | bad n θ i} from h)]
          exact zero_le
      _ ≤ _ := by
        gcongr 2
        exact Finset.single_le_sum (f := sumBad badNet n) (fun _ _ => zero_le) hθ'
  have hsum : (∑' n, (C * G n + H n)) ≠ ⊤ := by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hC hMass, hE⟩
  exact tiltBadMass_tsum_ne_top_of_eventually_le hfinite hsum hterm

end MatrixChaos.Spectra
