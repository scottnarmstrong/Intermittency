module

public import MatrixChaos.Frozen.Defs.IsRandomDistribution
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import MatrixChaos.Frozen.Defs.triadicE
import MatrixChaos.Composition.Signed.Ibp.Bridge
import MatrixChaos.Composition.Signed.Ibp.Variance

/-! # Separating `M^disc` from `M^comp` by a pairing

`sections/11-pf-comparisons.tex:13-20`: for a divergence-free `v ∈ C_c^∞` and a unit vector `e`,
`⟨v, M^comp e⟩ = 0` almost surely, while `⟨v, M^disc e⟩` has variance at least `V > 0` (the variance
bound, as a lower bound for every `L²` limit of the `⟨v, E_N^disc e⟩`). Hence the laws of the
pairings with `Φ = v ⊗ e` differ.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos.CompDisc

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'}

/-- The laws of `⟨Φ, M^disc⟩` and `⟨Φ, M^comp⟩` differ for `Φ = v ⊗ e`, when every `L²` limit of
`⟨v ⊗ e, E_N^disc⟩` has variance at least `V > 0` and `⟨v ⊗ e, M^comp⟩ = 0` almost surely. -/
theorem exists_not_identDistrib
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {β V : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hvc : HasCompactSupport v) (hdiv : ∀ x, (jacobian v x).trace = 0) (e : Fin d → ℝ)
    (hV : 0 < V)
    (hVZ : ∀ Z : Ω → ℝ, MemLp Z 2 P →
      Tendsto (fun N : ℕ => eLpNorm
        (fun ω => (∫ x, v x ⬝ᵥ (triadicE P X β N ω x *ᵥ e)) - Z ω) 2 P) atTop (𝓝 0) →
      V ≤ variance Z P)
    {Md : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hMd : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      MemLp (fun ω => matPairing Φ (Md ω)) 2 P ∧
        Tendsto (fun N : ℕ => eLpNorm (fun ω =>
          funPairing (testMatrix Φ) (triadicE P X β N ω) - matPairing Φ (Md ω)) 2 P)
          atTop (𝓝 0))
    {Mc : Ω' → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hMc : ∀ᵐ ω ∂P', ∀ (e : Fin d → ℝ)
      (v : Fin d → TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤),
      (∀ x, (jacobian (fun z i => v i z) x).trace = 0) →
        matPairing (fun i j => e j • v i) (Mc ω) = 0) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (Md ω)) (fun ω' => matPairing Φ (Mc ω')) P P' := by
  let v' (i : Fin d) : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    ⟨fun x => v x i, contDiff_pi.1 hv i, hvc.comp_left (g := fun u : Fin d → ℝ => u i) rfl,
      Set.subset_univ _⟩
  have hΦ : ∀ i j x, (fun i j => e j • v' i) i j x = v x i * e j := fun i j x => mul_comm _ _
  obtain ⟨hmem, htend⟩ := hMd fun i j => e j • v' i
  simp_rw [funPairing_testMatrix_eq_integral_dotProduct hΦ] at htend
  exact ⟨_, not_identDistrib_of_variance_pos_of_ae_eq_zero (hV.trans_le (hVZ _ hmem htend))
    (hMc.mono fun ω hω => hω e v' hdiv)⟩

end MatrixChaos.CompDisc
