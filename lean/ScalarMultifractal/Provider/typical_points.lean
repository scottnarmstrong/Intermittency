module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.partitionExponent
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import IntermittentField.Exponents.Conventions.Real
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Upper.TwoSided
import ScalarMultifractal.Frozen.pressure_fixed_intensity
import ScalarMultifractal.Typical.Slopes
import ScalarMultifractal.Typical.Upper

/-! # Typical points (Theorem 3.15)

Source: `sections/02-results.tex:201-207`, proof `sections/10-typical.tex:37-46`. The pressure exists by Theorem 3.6; the
slopes at one and the two bounds for the local dimensions are in `Typical/`. A measure below `τ` or `μ_ξ` has the same local
dimensions almost everywhere, which gives the restrictions to open sets and `μ_tr`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

noncomputable section

/-- Local dimensions between `a` and `b` pass to a dominated measure `ρ`, with the consequences for its dimensions. -/
private theorem dims_of_le {d : ℕ} {ν ρ : Measure (Vec d)} [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (h : ρ ≤ ν) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hν : ∀ᵐ x ∂ν, (a : EReal) ≤ lowerLocalDim ν x ∧ upperLocalDim ν x ≤ b) :
    (∀ᵐ x ∂ρ, (a : EReal) ≤ lowerLocalDim ρ x ∧ lowerLocalDim ρ x ≤ upperLocalDim ρ x ∧ upperLocalDim ρ x ≤ b) ∧
    (∀ hne : ρ ≠ 0, ∀ D ∈ ({lowerDimH ρ hne, upperDimH ρ hne, lowerDimP ρ hne, upperDimP ρ hne} : Set EReal),
      (a : EReal) ≤ D ∧ D ≤ b) ∧
    (a = b → IsExactDimensional ρ a) := by
  have h1 : ∀ᵐ x ∂ρ, (a : EReal) ≤ lowerLocalDim ρ x ∧ lowerLocalDim ρ x ≤ upperLocalDim ρ x ∧
      upperLocalDim ρ x ≤ b := by
    filter_upwards [Dimension.Measures.ae_localDim_eq_of_le h, (Measure.absolutelyContinuous_of_le h).ae_le hν]
      with x hx hx'
    exact ⟨hx.1 ▸ hx'.1, liminf_le_limsup, hx.2 ▸ hx'.2⟩
  refine ⟨h1, fun hne ↦ Dimension.Upper.dimensions_mem_of_ae hne ha hb (h1.mono fun _ hx ↦ hx.1)
    (h1.mono fun _ hx ↦ hx.2.2), ?_⟩
  rintro rfl
  exact h1.mono fun x hx ↦ ⟨le_antisymm (hx.2.1.trans hx.2.2) hx.1, le_antisymm hx.2.2 (hx.1.trans hx.2.1)⟩

/-- Theorem 3.15 (typical points), in the form. -/
theorem typical_points (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    let dimsIn : (ν : Measure (Vec d)) → [IsFiniteMeasure ν] → ν ≠ 0 → ℝ → ℝ → Prop :=
      fun ν _ hν a b ↦ ∀ D ∈ ({lowerDimH ν hν, upperDimH ν hν, lowerDimP ν hν, upperDimP ν hν} :
        Set EReal), (a : EReal) ≤ D ∧ D ≤ b
    let bracket : Measure (Vec d) → Vec d → ℝ → ℝ → Prop := fun ν x a b ↦
      (a : EReal) ≤ lowerLocalDim ν x ∧ lowerLocalDim ν x ≤ upperLocalDim ν x ∧
        upperLocalDim ν x ≤ b
    ∃ γtyp C : ℝ, 0 < γtyp ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γtyp →
      let h : ℝ := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξe : ℝ → ℝ,
        (∀ p ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), IsInviscidExponent M p (ξe p) ∧
          ∀ x : ℝ, IsInviscidExponent M p x → x = ξe p) ∧
        (∀ q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
          ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q) ∧
        ConvexOn ℝ (Set.Icc (3 / 4 : ℝ) (5 / 4)) (fun q ↦ ξe (2 * q) - γ * q) ∧
        let μe : ℝ → ℝ := fun q ↦ ξe (2 * q) - γ * q
        let T : ℝ → ℝ := fun q ↦ (d : ℝ) * (q - 1) - μe q
        ξe 2 = γ ∧
        ∃ mplus mminus : ℝ,
          HasDerivWithinAt μe mplus (Set.Ioi 1) 1 ∧
          HasDerivWithinAt μe mminus (Set.Iio 1) 1 ∧
          HasDerivWithinAt T ((d : ℝ) - mplus) (Set.Ioi 1) 1 ∧
          HasDerivWithinAt T ((d : ℝ) - mminus) (Set.Iio 1) 1 ∧
          |((d : ℝ) - mplus) - d + 2 * γ / (d + 2)| ≤ C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          |((d : ℝ) - mminus) - d + 2 * γ / (d + 2)| ≤ C * γ * h ^ (-(1 / 2 : ℝ)) ∧
          ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
          ∀ᵐ ω ∂M.P.toMeasure, ∃ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
            (∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
              (let ρ := energyMeasureOf s (μ ω) hA
               (∀ (q : ℝ) (hq : q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)),
                  0 < ρ (cube 0 (-2)) →
                  Tendsto (fun k : ℕ ↦ MatrixChaos.partitionExponent ρ q
                    (cubeCells 0 (-2) (-((k : ℤ) + 2)) (by omega)) (k + 2)
                    (by omega) (by linarith [hq.1])
                    (cubeCells_nonempty 0 (-2) _ (by omega))
                    (cubeCells_measurableSet 0 (-2) _ (by omega)))
                    atTop (𝓝 (T q : EReal))) ∧
               (∀ (j : ℕ) (z : Fin d → ℤ), ∀ hj : 2 ≤ j,
                  cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) →
                  0 < ρ (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
                  ∀ (q : ℝ) (hq : q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)),
                    Tendsto (fun k : ℕ ↦ MatrixChaos.partitionExponent ρ q
                      (cubeCells z (-(j : ℤ)) (-((j : ℤ) + k)) (by omega)) (j + k)
                      (by omega) (by linarith [hq.1])
                      (cubeCells_nonempty z (-(j : ℤ)) _ (by omega))
                      (cubeCells_measurableSet z (-(j : ℤ)) _ (by omega)))
                      atTop (𝓝 (T q : EReal)))) ∧
              (∀ᵐ x ∂energyMeasureOf s (μ ω) hA, x ∈ closure (cube 0 0) →
                bracket (energyMeasureOf s (μ ω) hA) x (d - mplus) (d - mminus)) ∧
              (∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 →
                ∀ᵐ x ∂(energyMeasureOf s (μ ω) hA).restrict V, x ∈ V →
                  bracket ((energyMeasureOf s (μ ω) hA).restrict V) x (d - mplus)
                    (d - mminus)) ∧
              (∀ hne : energyMeasureOf s (μ ω) hA ≠ 0,
                dimsIn (energyMeasureOf s (μ ω) hA) hne (d - mplus) (d - mminus)) ∧
              (∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 →
                ∀ hne : (energyMeasureOf s (μ ω) hA).restrict V ≠ 0,
                  dimsIn ((energyMeasureOf s (μ ω) hA).restrict V) hne (d - mplus)
                    (d - mminus)) ∧
              (mplus = mminus →
                IsExactDimensional (energyMeasureOf s (μ ω) hA) (d - mplus) ∧
                ∀ V : Set (Vec d), IsOpen V → V ⊆ cube 0 0 →
                  IsExactDimensional ((energyMeasureOf s (μ ω) hA).restrict V)
                    (d - mplus))) ∧
            (∀ hne : centralTraceMeasure (μ ω) hA ≠ 0,
              0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
              dimsIn (centralTraceMeasure (μ ω) hA) hne (d - mplus) (d - mminus)) ∧
            (mplus = mminus → 0 < centralTraceMeasure (μ ω) hA (cube 0 (-2)) →
              IsExactDimensional (centralTraceMeasure (μ ω) hA) (d - mplus)) := by
  have : NeZero d := ⟨by omega⟩
  intro dimsIn bracket
  obtain ⟨γ₁, C, h₁, hC, H₁⟩ := pressure_fixed_intensity d hd cstar hcstar κ hκ (3 / 2) (5 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨γ₂, h₂, H₂⟩ := Typical.exists_lower_at_one d hd cstar hcstar κ hκ
  obtain ⟨γ₃, h₃, H₃⟩ := Typical.exists_upper_at_one d hd cstar hcstar κ hκ
  obtain ⟨γ₄, h₄, -, H₄⟩ := exconv_blockLength_threshold hκ.1 16 one_pos
  refine ⟨min (min γ₁ γ₂) (min (min γ₃ γ₄) (1 / (2 + 2 * C))), 1 + 2 * C, by positivity, by positivity,
    fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, ⟨hle₃, hle₄⟩, hle₅⟩ := hle
  intro h M hM hrot
  obtain ⟨ξe, hval, -, -, hconv, hbound, hdiss, Hμ⟩ := H₁ γ hγ hle₁ M hM hrot
  obtain ⟨hμconv, mp, mm, hp, hm, hTp, hTm, hbp, hbm, hp1, hm1⟩ :=
    Typical.exists_slopes_at_one d hγ (H₄ γ hγ hle₄).1 hC hle₅ hconv hbound
  have hdiss' : ∀ q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), IsDissipationExponent M q (ξe (2 * q) - γ * q) ∧
      ∀ x : ℝ, IsDissipationExponent M q x → x = ξe (2 * q) - γ * q :=
    fun q hq ↦ hdiss q ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨hξ2, Hlow⟩ := H₂ γ hγ hle₂ M hM hrot ξe fun q hq ↦ (hdiss' q hq).1
  refine ⟨ξe, hval, hdiss', hμconv, ?_⟩
  intro μe T
  refine ⟨hξ2, mp, mm, hp, hm, hTp, hTm, hbp, hbm, fun μ hμ ↦ ?_⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hT (q : ℝ) : (d : ℝ) * (2 * q / 2 - 1) - (ξe (2 * q) - γ * (2 * q / 2)) = T q := by
    simp only [T, μe, mul_div_cancel_left₀ q (two_ne_zero (α := ℝ))]
  have hmem {q : ℝ} (hq : q ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)) : 2 * q ∈ Set.Icc (3 / 2 : ℝ) (5 / 2) :=
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have e (q : ℝ) : 2 * q / 2 = q := by ring
  filter_upwards [(Hμ μ hμ).2, Hlow mp hp μ hμ, H₃ γ hγ hle₃ M hM hrot ξe (fun p hp ↦ (hval p hp).1) hξ2 mm hm μ hμ]
    with ω ⟨hA, Hdir, Htr, Hcell⟩ ⟨_, hlow⟩ ⟨_, hup⟩
  have hb (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) : ∀ᵐ x ∂energyMeasureOf s (μ ω) hA,
      (((d : ℝ) - mp : ℝ) : EReal) ≤ lowerLocalDim (energyMeasureOf s (μ ω) hA) x ∧
        upperLocalDim (energyMeasureOf s (μ ω) hA) x ≤ (((d : ℝ) - mm : ℝ) : EReal) := (hlow s).and (hup s)
  have hsub {ν ρ : Measure (Vec d)} [IsFiniteMeasure ν] [IsFiniteMeasure ρ] (hρ : ρ ≤ ν) :=
    dims_of_le hρ (a := (d : ℝ) - mp) (b := (d : ℝ) - mm) (by linarith) (by linarith)
  refine ⟨hA, fun s ↦ ⟨⟨fun q hq hpos ↦ ?_, fun j z hj hz hpos q hq ↦ ?_⟩, ?_, fun V _ _ ↦ ?_, ?_, fun V _ _ ↦ ?_,
    fun hmm ↦ ⟨?_, fun V _ _ ↦ ?_⟩⟩, ?_, fun hmm _ ↦ ?_⟩
  · cases s with
    | none =>
      have := Htr (2 * q) (hmem hq) hpos
      rw [hT] at this
      simp only [e] at this
      exact this
    | some ξ =>
      have := (Hdir (2 * q) (hmem hq) ξ.1 ξ.2 hpos).1
      rw [hT] at this
      simp only [e] at this
      exact this
  · cases s with
    | none =>
      have := (Hcell j z hj hz).2 (2 * q) (hmem hq) hpos
      rw [hT] at this
      simp only [e] at this
      exact this
    | some ξ =>
      have := ((Hcell j z hj hz).1 (2 * q) (hmem hq) ξ.1 ξ.2 hpos).1
      rw [hT] at this
      simp only [e] at this
      exact this
  · exact (hsub le_rfl (hb s)).1.mono fun x hx _ ↦ hx
  · exact (hsub Measure.restrict_le_self (hb s)).1.mono fun x hx _ ↦ hx
  · exact (hsub le_rfl (hb s)).2.1
  · exact (hsub Measure.restrict_le_self (hb s)).2.1
  · exact (hsub le_rfl (hb s)).2.2 (by rw [hmm])
  · exact (hsub Measure.restrict_le_self (hb s)).2.2 (by rw [hmm])
  · exact fun hne _ ↦ (hsub (ρ := centralTraceMeasure (μ ω) hA) Measure.restrict_le_self (hb none)).2.1 hne
  · exact (hsub (ρ := centralTraceMeasure (μ ω) hA) Measure.restrict_le_self (hb none)).2.2 (by rw [hmm])

end

end ScalarMultifractal.Provider
