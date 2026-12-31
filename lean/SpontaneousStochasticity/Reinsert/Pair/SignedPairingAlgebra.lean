module

public import SpontaneousStochasticity.Reinsert.PairingSymmetry
public import SpontaneousStochasticity.Interfaces.Reinsert
public import SpontaneousStochasticity.Reinsert.Close.BlockPotentials
import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Grad.AdjointField

/-! # The reinsertion pairing as four bilinear terms -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Diffstat
open scoped ENNReal InnerProductSpace

/-- The two sign average eliminates the odd linear terms, as in
sections/05-contraction.tex:296–299. -/
theorem reinsertion_even_inner_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v dp dm ep em : E) :
    (((⟪u + dp, v + ep⟫_ℝ + ⟪u + dm, v + em⟫_ℝ) / 2) - ⟪u, v⟫_ℝ) =
      (⟪dp, ep⟫_ℝ + ⟪dm, em⟫_ℝ) / 2 +
      ⟪u, (1 / 2 : ℝ) • (ep + em)⟫_ℝ + ⟪(1 / 2 : ℝ) • (dp + dm), v⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The canonical correctors for each of the three stationary block
coefficients exist in both orientations. -/
theorem reinsertion_exists_stationary_block_family {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h) (e : Vec d) :
    let a (s : Option Bool) (ω : ShellSequence d) := ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0
    ∃ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P (a s) e (F s)) ∧
      (∀ s, IsShellStationaryGradient P (fun ω => (a s ω).transpose) e (Ft s)) := by
  intro a
  let hk (s : Option Bool) := reinsertion_block_skew_class hP m h h₀ hh₀ h₀h s
  refine ⟨fun s => stationaryCorrection hP (hk s) ν e,
    fun s => stationaryCorrection hP (stationarySkewField_neg (hk s)) ν e,
    (fun s => stationaryCorrection_spec hP (hk s) ν e), ?_⟩
  intro s
  have he (ω : ShellSequence d) : (a s ω).transpose =
      ν.1 • (1 : Mat d) + -reinsertionBlockSkew m h h₀ s ω 0 := by
    change (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose = _
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, (hk s).2.2.1]
  simpa only [he] using stationaryCorrection_spec hP (stationarySkewField_neg (hk s)) ν e

/-- The four stationary inner products in the even pairing decomposition
use the neutral full gradients and only the indicated individual signed
or even corrections. -/
theorem reinsertion_pairing_difference_eq_inner {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (e : Vec d) (he : vecNormSq e = 1) (F Ft : Option Bool → ShellGradientL2 P)
    (hF : ∀ s, IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s))
    (hFt : ∀ s, IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s))
    {ρ : ℝ} (hk : IsStationarySkewField P (reinsertionBlockSkew m h h₀ none) ρ) :
    let S (v : ℝ) := if hv : 0 < v then (effectiveDiffusivity P hP (m + h) ⟨v, hv⟩ : ℝ) else 0
    let V := stationaryFullGradient P e (F none)
    let W := stationaryFullGradient P e (Ft none)
    let D (s : Bool) := F (some s) - F none
    let E (s : Bool) := Ft (some s) - Ft none
    let D₀ := (1 / 2 : ℝ) • (D false + D true)
    let E₀ := (1 / 2 : ℝ) • (E false + E true)
    ν.1 * derivWithin S (Set.Ioi 0) ν.1 - Interfaces.Omit.omittedStationaryPairing hP hk ν e =
      (ν.1 * ⟪D false, E false⟫_ℝ + ν.1 * ⟪D true, E true⟫_ℝ) / 2 +
      ν.1 * ⟪V, E₀⟫_ℝ + ν.1 * ⟪D₀, W⟫_ℝ := by
  intro S V W D E D₀ E₀
  have hf₁ := hF (some false)
  have hf₂ := hF (some true)
  have ht₁ := hFt (some false)
  have ht₂ := hFt (some true)
  have hf₀ := hF none
  have ht₀ := hFt none
  dsimp only [reinsertionBlockSkew] at hf₁ hf₂ ht₁ ht₂ hf₀ ht₀
  have hDer := reinsertion_derivative_eq_signed_pairing hP m h h₀ hh₀ h₀h ν e he
    (F (some false)) (Ft (some false)) (F (some true)) (Ft (some true)) (F none) (Ft none)
    hf₁ ht₁ hf₂ ht₂ hf₀ ht₀
  have he₁ : F none = stationaryCorrection hP hk ν e :=
    (existsUnique_stationaryCorrection hP hk ν e).unique (hF none)
      (stationaryCorrection_spec hP hk ν e)
  have ht (ω : ShellSequence d) :
      (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ none ω 0).transpose =
      ν.1 • (1 : Mat d) + -reinsertionBlockSkew m h h₀ none ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hk.2.2.1]
  have hFt₀ : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + -reinsertionBlockSkew m h h₀ none ω 0) e (Ft none) := by
    simpa only [ht] using hFt none
  let hkt := stationarySkewField_neg hk
  have he₂ : Ft none = stationaryCorrection hP hkt ν e :=
    (existsUnique_stationaryCorrection hP hkt ν e).unique hFt₀ (stationaryCorrection_spec hP hkt ν e)
  have hO : Interfaces.Omit.omittedStationaryPairing hP hk ν e = ν.1 * ⟪V, W⟫_ℝ := by
    dsimp only [Interfaces.Omit.omittedStationaryPairing, V, W]
    rw [← he₁, ← he₂]
  have hI (s : Bool) : ⟪V + D s, W + E s⟫_ℝ =
      ∫ ω, ⟪HilbertVec.ofVec e + F (some s) ω, HilbertVec.ofVec e + Ft (some s) ω⟫_ℝ ∂P.toMeasure := by
    have hu : V + D s = stationaryFullGradient P e (F (some s)) := by
      dsimp only [V, D, stationaryFullGradient]
      abel
    have hv : W + E s = stationaryFullGradient P e (Ft (some s)) := by
      dsimp only [W, E, stationaryFullGradient]
      abel
    rw [hu, hv, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_stationaryFullGradient_apply e (F (some s)),
      ae_stationaryFullGradient_apply e (Ft (some s))] with ω h₁ h₂
    rw [h₁, h₂]
  change ν.1 * derivWithin S (Set.Ioi 0) ν.1 =
    ν.1 / 2 * ((∫ ω, ⟪HilbertVec.ofVec e + F (some false) ω,
      HilbertVec.ofVec e + Ft (some false) ω⟫_ℝ ∂P.toMeasure) +
      (∫ ω, ⟪HilbertVec.ofVec e + F (some true) ω,
      HilbertVec.ofVec e + Ft (some true) ω⟫_ℝ ∂P.toMeasure)) at hDer
  rw [hDer, hO, ← hI false, ← hI true]
  have heven := congrArg (ν.1 * ·)
    (reinsertion_even_inner_decomposition V W (D false) (D true) (E false) (E true))
  dsimp only [D₀, E₀]
  calc
    _ = ν.1 * (((⟪V + D false, W + E false⟫_ℝ + ⟪V + D true, W + E true⟫_ℝ) / 2)
        - ⟪V, W⟫_ℝ) := by ring
    _ = _ := heven.trans (by ring)

end SpontaneousStochasticity.Reinsert
