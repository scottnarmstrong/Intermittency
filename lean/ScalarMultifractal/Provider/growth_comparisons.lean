module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MatrixChaos.Frozen.Defs.frobNorm
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
import ScalarMultifractal.Growth.Directions.Compact
import ScalarMultifractal.Growth.Directions.Inviscid
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Growth.Directions.Viscous
import ScalarMultifractal.Growth.Holder.Main
import ScalarMultifractal.Growth.Short.Main
import ScalarMultifractal.SignedPerm.Average

/-! # Growth and comparisons (Lemma 6.4)

Source: `sections/06-pressure.tex:79-91`. The clauses are proved in `Growth/`: monotonicity, short
growth, the comparison of rows, columns and Frobenius norms, the cells near a compact set, and the
half-Hölder seminorm. Here the thresholds and the constants depending on `γ` are combined. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal
open ScalarMultifractal.Growth

namespace ScalarMultifractal.Provider

/-- Lemma 6.4 (growth and comparisons), in the form. -/
theorem growth_comparisons (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ p0 P : ℝ, 1 < p0 → p0 < 2 → 2 < P →
    let p1 : ℝ := (1 + p0) / 2
    let P1 : ℝ := P + 1
    let c : ℝ := min (1 / (d : ℝ)) ((d : ℝ) ^ (-P1 / 2))
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      let h : ℝ := blockLength κ γ
      let frob0 : ℝ → ℤ → (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun s N y ω ↦
        frobNorm (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ^ s
      let V : Set (EuclideanSpace ℝ (Fin d)) := {x | WithLp.ofLp x ∈ cube 0 0}
      ∃ Cγ : ℝ, 0 < Cγ ∧
      -- (a)
      (∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s ∈ Set.Icc p1 P1, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          (∀ (N N' : ℤ) (hN : 2 ≤ N) (hN' : N ≤ N'),
            inviscidStructureFn M e' s N hN ≤ inviscidStructureFn M e' s N' (by omega)) ∧
          (∀ (N : ℤ) (hN : 2 ≤ N),
            ENNReal.ofReal ((3 / 4 : ℝ) ^ s) ≤ inviscidStructureFn M e' s N hN) ∧
          ∀ (k : ℤ) (hk : 2 ≤ k) (i : ℕ),
            inviscidStructureFn M e' s (k + i) (by omega) ≤
              ENNReal.ofReal (Cγ * (3 : ℝ) ^ (γ * growthExponent d s * (1 + C / h) * i)) *
                inviscidStructureFn M e' s k hk) ∧
      -- (b)
      (∀ (B : Mat d) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ s : ℝ, 0 < s → s ≤ 2 →
        frobNorm B ^ s / d ≤
          (Fintype.card (Equiv.Perm (Fin d) × (Fin d → Bool)) : ℝ)⁻¹ *
            ∑ πε : Equiv.Perm (Fin d) × (Fin d → Bool),
              Book.Ch02.vecNorm (matVecMul (matTranspose B)
                (fun i ↦ (if πε.2 i then -1 else 1) * e' (πε.1 i))) ^ s) ∧
      (∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s ∈ Set.Icc p1 P1, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          (∀ (m n : ℤ) (hl : n + 2 ≤ m),
            let rowI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
              ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
                Book.Ch02.vecNorm (matVecMul (matTranspose
                  (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ s)
            let colI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
              ENNReal.ofReal (spatialAvg M s m n hl e' ω)
            let frobI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
              ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
                frobNorm (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω) ^ s)
            let Row : ℝ≥0∞ := structureFn M e' s m n hl
            let Col : ℝ≥0∞ := ∫⁻ ω, colI ω ∂M.P.toMeasure
            let F : ℝ≥0∞ := ∫⁻ ω, frobI ω ∂M.P.toMeasure
            AEMeasurable rowI M.P.toMeasure ∧ AEMeasurable colI M.P.toMeasure ∧
            AEMeasurable frobI M.P.toMeasure ∧ F < ⊤ ∧
            ENNReal.ofReal c * F ≤ Row ∧ Row ≤ F ∧ ENNReal.ofReal c * F ≤ Col ∧ Col ≤ F) ∧
          ∀ (N : ℤ) (hN : 2 ≤ N),
            let rowI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
              ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
                Book.Ch02.vecNorm (matVecMul (matTranspose
                  (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ s)
            let colI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
              ENNReal.ofReal (inviscidSpatialAvg s 0 (-N) (by omega) e' ω)
            let frobI : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
              ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦ frob0 s N y ω)
            let Row : ℝ≥0∞ := inviscidStructureFn M e' s N hN
            let Col : ℝ≥0∞ := ∫⁻ ω, colI ω ∂M.P.toMeasure
            let F : ℝ≥0∞ := ∫⁻ ω, frobI ω ∂M.P.toMeasure
            AEMeasurable rowI M.P.toMeasure ∧ AEMeasurable colI M.P.toMeasure ∧
            AEMeasurable frobI M.P.toMeasure ∧ F < ⊤ ∧
            ENNReal.ofReal c * F ≤ Row ∧ Row ≤ F ∧ ENNReal.ofReal c * F ≤ Col ∧ Col ≤ F) ∧
      -- (c)
      (∀ K' : Set (Vec d), IsCompact K' → K' ⊆ cube 0 0 → ∃ CK : ℝ, 0 < CK ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ s ∈ Set.Icc p1 P1, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (k : ℤ) (hk : 2 ≤ k),
          let cells : Set (Fin d → ℤ) :=
            {y | y ∈ cellIndex d (-k) 0 ∧ (cube (latticePt (-k) y) (-k) ∩ K').Nonempty}
          (∀ y ∈ cells, AEMeasurable (fun ω ↦ ENNReal.ofReal (frob0 s k y ω)) M.P.toMeasure ∧
            ∫⁻ ω, ENNReal.ofReal (frob0 s k y ω) ∂M.P.toMeasure < ⊤) ∧
          ∑ᶠ y ∈ cells, volume (cube (latticePt (-k) y) (-k)) *
              ∫⁻ ω, ENNReal.ofReal (frob0 s k y ω) ∂M.P.toMeasure ≤
            ENNReal.ofReal CK * inviscidStructureFn M e' s k hk) ∧
      -- (d)
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          let hold : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
            eHolderNorm (1 / 2 : ℝ≥0) (fun x : V ↦ inviscidSolution 0 ξ ω (WithLp.ofLp x.1)) ^ P1
          AEMeasurable hold M.P.toMeasure ∧ ∫⁻ ω, hold ω ∂M.P.toMeasure ≤ ENNReal.ofReal Cγ := by
  have : NeZero d := ⟨by omega⟩
  intro p0 P hp0 hp02 hP p1 P1 c
  have h1 : 1 ≤ p1 := by simp only [p1]; linarith
  have h1P : p1 ≤ P1 := by simp only [p1, P1]; linarith
  have hP1 : 1 ≤ P1 := h1.trans h1P
  obtain ⟨γa, C, hγa, hC, Ha⟩ :=
    exists_inviscidStructureFn_short_growth d hd cstar hcstar κ hκ p1 P1 h1 h1P
  obtain ⟨γm, hγm, Hm⟩ := exists_inviscidStructureFn_monotone d hd cstar hcstar
  obtain ⟨γb, hγb, Hb⟩ := exists_inviscidStructureFn_directions d hd cstar hcstar P1
  obtain ⟨γc, hγc, Hc⟩ := exists_compact_sum_le d hd cstar hcstar P1 hP1
  obtain ⟨γd, D, hγd, hD, Hd⟩ :=
    Holder.exists_lintegral_eHolderNorm_half_le d hd cstar hcstar.1 P1 (by linarith)
  refine ⟨min γa (min γm (min γb (min γc γd))), C, by positivity, hC, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hla, hlm, hlb, hlc, hld⟩ := hle
  intro h frob0 V
  obtain ⟨-, Cg, hCg, Hg⟩ := Ha γ hγ hla
  refine ⟨max Cg D, lt_max_of_lt_left hCg, fun M hM hrot s hs e' he' ↦ ?_,
    SignedPerm.signedPerm_avg_ge, fun M hM hrot s hs e' he' ↦ ?_, fun K' hK hKD ↦ ?_,
    fun M hM hrot ξ hξ ↦ ?_⟩
  · obtain ⟨hmono, hlow⟩ := Hm γ hγ hlm M hM hrot s (h1.trans hs.1) e' he'
    refine ⟨hmono, hlow, fun k hk i ↦ (Hg M hM hrot s hs e' he' k hk i).trans ?_⟩
    gcongr
    exact le_max_left _ _
  · exact ⟨structureFn_directions d hd cstar hcstar P1 γ M hM hrot s (h1.trans hs.1) hs.2 e' he',
      Hb γ hγ hlb M hM hrot s (h1.trans hs.1) hs.2 e' he'⟩
  · obtain ⟨CK, hCK, H⟩ := Hc γ hγ hlc K' hK hKD
    exact ⟨CK, hCK, fun M hM hrot s hs ↦ H M hM hrot s (h1.trans hs.1) hs.2⟩
  · obtain ⟨hme, hbd⟩ := Hd γ hγ hld M hM hrot ξ hξ
    exact ⟨hme, hbd.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end ScalarMultifractal.Provider
