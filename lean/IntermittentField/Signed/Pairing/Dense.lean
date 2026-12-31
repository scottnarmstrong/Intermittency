module

public import IntermittentField.Signed.Pairing.Limit
import IntermittentField.Inviscid.Sobolev.Energy.Approx

/-!
# Test functions are dense in `H^s` among compactly supported fields

`sections/07-inviscid.tex:184, 244`. For `g : ℝ^d → ℝ^{d×d}` with compact support and each entry in SS's `H^s`
there are matrix test functions converging to `g` in `H^s` (`sgpair_approx_exists`); this is the dyadic
mollification `ivsob_approx` entrywise. With it, the pairing of a bounded linear functional with such a `g`
exists (`sgpair_exists`).
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity MatrixChaos Homogenization
  TemperedDistribution
open scoped ENNReal

variable {d : ℕ}

/-- A smooth compactly supported function on `Vec d` is a test function on `EuclideanSpace ℝ (Fin d)`. -/
theorem sgpair_exists_test {φ : Vec d → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ) :
    ∃ T : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ∀ x, T x = φ (WithLp.ofLp x) :=
  ⟨⟨fun x ↦ φ (WithLp.ofLp x),
    h1.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff,
    h2.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph,
    Set.subset_univ _⟩, fun _ ↦ rfl⟩

/-- Entrywise density: a compactly supported `f ∈ H^s` is the `H^s` limit of smooth compactly supported
functions. -/
theorem sgpair_entry_approx {s : ℝ} {f : Vec d → ℝ} (hfc : HasCompactSupport f) {C : ℝ}
    (hf : HasSobolevNormLE s f C) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k) ∧ HasCompactSupport (φ k)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, HasSobolevNormLE s (fun y ↦ φ k y - f y) ε := by
  obtain ⟨u, v, hu, hv, -⟩ := hf
  obtain ⟨φ, S, V, h, hlim⟩ := ivsob_approx s isOpen_univ hfc (Set.subset_univ _) u v hu hv
  refine ⟨φ, fun k ↦ ⟨(h k).1, (h k).2.1⟩, fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with k hk
  refine ⟨S k - u, V k - v, ?_, ?_, ?_⟩
  · filter_upwards [(h k).2.2.2.1, hu, Lp.coeFn_sub (S k) u] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
    simp
  · set T := Lp.toTemperedDistributionCLM (E := EuclideanSpace ℝ (Fin d)) ℂ volume 2 with hT
    have h₁ : besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (T (S k)) = T (V k) := (h k).2.2.2.2
    have h₂ : besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (T u) = T v := hv
    show besselPotential (EuclideanSpace ℝ (Fin d)) ℂ s (T (S k - u)) = T (V k - v)
    simp only [map_sub, h₁, h₂]
  · exact (dist_eq_norm (V k) v ▸ hk).le

/-- Matrix test functions converging to a compactly supported `g` in `H^s`. -/
theorem sgpair_approx_exists {s : ℝ} {g : EuclideanSpace ℝ (Fin d) → Mat d} (hgc : HasCompactSupport g)
    (hg : ∀ i k, ∃ C, HasSobolevNormLE s (fun y : Vec d ↦ g (WithLp.toLp 2 y) i k) C) :
    ∃ φ : ℕ → SgpairTests d, SgpairApprox s φ g := by
  have hc i k : HasCompactSupport (fun y : Vec d ↦ g (WithLp.toLp 2 y) i k) :=
    (hgc.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph).comp_left
      (g := fun M : Mat d ↦ M i k) rfl
  choose C hC using hg
  choose φ h1 h2 using fun i k ↦ sgpair_entry_approx (hc i k) (hC i k)
  choose T hT using fun i k n ↦ sgpair_exists_test (h1 i k n).1 (h1 i k n).2
  refine ⟨fun n i k ↦ T i k n, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 fun k ↦ h2 i k ε hε] with n hn i k
  convert hn i k using 2 with y
  rw [hT]

/-- **Existence of the pairing** `⟨L, g⟩_{H^{-s},H^s}` (07:184, 07:195) for a bounded linear functional `L`
and a compactly supported `g` with entries in `H^s`. -/
theorem sgpair_exists {s : ℝ} (hs : 0 ≤ s) {L : SgpairTests d → ℝ} (hL : IsLinearMap ℝ L)
    (hLb : sobolevNegNorm s L ≠ ⊤) {g : EuclideanSpace ℝ (Fin d) → Mat d} (hgc : HasCompactSupport g)
    (hg : ∀ i k, ∃ C, HasSobolevNormLE s (fun y : Vec d ↦ g (WithLp.toLp 2 y) i k) C) :
    ∃ c, IsSobolevPairing s L g c := by
  obtain ⟨φ, hφ⟩ := sgpair_approx_exists hgc hg
  exact sgpair_exists_of_approx hs hL hLb hφ

end IntermittentField
