module

public import AnomalousScaling.FirstOrder.Defs.Lattice
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.PropC.Chain
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# Consequences of the good event: lattice cubes and chains

For the proof of AZ Lemma `l.fo.good` (`sections/13-first-order.tex:212-226`): the cubes of the
cells are lattice cubes, the suprema in `B_φ(U)` and `B^0_φ(U)` reduce to inner cubes
(`13:219`, `13:225`), and Lemma `l.fo.propagation`(c) along the concentric cubes of an inner cube
up to the scale `m_V - 2` (`13:217`, `13:223`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- A translate of a lattice point by a coarser lattice point is a lattice point. -/
theorem foGood_lattice_add {L' j : ℤ} (hj : L' - 2 ≤ j) {y : Vec d}
    (hy : ∃ w : Fin d → ℤ, y = latticePt (L' - 2) w) (z : Fin d → ℤ) :
    ∃ w : Fin d → ℤ, y + latticePt j z = latticePt (L' - 2) w := by
  obtain ⟨w, rfl⟩ := hy
  refine ⟨w + (3 : ℤ) ^ (j - (L' - 2)).toNat • z, funext fun i ↦ ?_⟩
  have h3 : (3 : ℝ) ^ (L' - 2) * (3 : ℝ) ^ (j - (L' - 2)).toNat = (3 : ℝ) ^ j := by
    rw [← zpow_natCast, ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    lia
  simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination -(z i : ℝ) * h3

/-- The cubes of `Q̃_l(V)`, `l > L'`, are lattice cubes of `V`. -/
theorem foGood_lattice_foCentres {L' mV l : ℤ} {xV : Vec d}
    (hxV : ∃ w : Fin d → ℤ, xV = latticePt (L' - 2) w) (hl : L' < l) (hlm : l ≤ mV)
    {z : Fin d → ℤ} (hz : z ∈ foCentres d l mV) :
    IsFoLatticeCube L' xV mV (xV + latticePt (l - 1) z) l :=
  ⟨hl.le, hlm, foGood_lattice_add (by lia) hxV z, foCentres_cube_subset hz xV⟩

/-- The cubes of `𝒬_k(y + □_t)`, `k ≥ L'`, are lattice cubes when `y + □_t` is one. -/
theorem foGood_lattice_cellIndex {L' mV k t : ℤ} {xV y : Vec d}
    (hy : IsFoLatticeCube L' xV mV y t) (hk : L' ≤ k) (hkt : k ≤ t) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d k t) : IsFoLatticeCube L' xV mV (y + latticePt k z) k := by
  obtain ⟨hz', heq⟩ := three_smul_mem_foCentres hkt hz
  have hsub := foCentres_cube_subset hz' y
  rw [heq] at hsub
  exact ⟨hk, hkt.trans hy.2.1, foGood_lattice_add (by lia) hy.2.2.1 z, hsub.trans hy.2.2.2⟩

/-- **`13:219`, `13:225`**: let `U` be `r`-inner, `r ≤ 3`. A quantity of the cubes which is
comparable between cubes of nearby scales has its supremum over the cubes of `B_φ(U)` bounded
through the `(r+1)`-inner cubes of scale at most `k + 3` and, if `k ≥ m_V - 7`, through `V`. -/
theorem foGood_sup_le {r : ℕ} (hr : r ≤ 3) {L' mV k t : ℤ} {xV y : Vec d}
    (hxV : ∃ w : Fin d → ℤ, xV = latticePt (L' - 2) w) (hU : IsFoInner r L' xV mV y t)
    (hk : L' < k) {X : Vec d → ℤ → ℝ≥0∞} {A b : ℝ≥0∞}
    (hmono : ∀ (c : Vec d) (l : ℤ) (c' : Vec d) (l' : ℤ), cube c l ⊆ cube c' l' →
      cube c' l' ⊆ cube xV mV → l' ≤ l + (5 : ℕ) → X c l ≤ A * X c' l')
    (hinner : ∀ (c : Vec d) (l : ℤ), IsFoInner (r + 1) L' xV mV c l → l ≤ k + 3 → X c l ≤ b)
    (hbig : mV ≤ k + 7 → X xV mV ≤ b) :
    (⨆ q ∈ foCubes xV mV k y t, X q.1 q.2) ≤ A * b := by
  refine iSup₂_le fun q hq ↦ ?_
  have hq2 : q.2 ≤ k + 2 := by
    rcases hq with ⟨h, -⟩ | h
    · exact h.le.trans (min_le_left _ _)
    · exact h.2.2.2.2.trans (min_le_left _ _)
  rcases foCubes_subset_inner hr hxV hU hk hq with ⟨y', l', hin, hl', hsub⟩ | ⟨h5, h7⟩
  · exact (hmono _ _ _ _ hsub hin.1.2.2.2 (by lia)).trans
      (mul_le_mul' le_rfl (hinner _ _ hin (by lia)))
  · exact (hmono _ _ _ _ (foCubes_subset hq) Set.Subset.rfl (by lia)).trans
      (mul_le_mul' le_rfl (hbig (by lia)))

/-- **`l.fo.propagation`(c) from an inner cube up to the scale `m_V - 2`** (`13:217`,
`13:223`), when the sums of the errors along the chains are at most `S ≤ ε̄`. -/
theorem foGood_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C εbar : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ ∀ (L' : ℤ) (xV : Vec d) (mV : ℤ)
      (η : CoeffField d), IsUniformlyElliptic (cube xV mV) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV mV), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ →
      (∀ y l, IsFoLatticeCube L' xV mV y l → foError (s / 8) σ y l η ≤ 1) →
      ∀ S : ℝ, S ≤ εbar → (∀ (y : Vec d) (T : Finset ℤ),
        (∀ t ∈ T, IsFoLatticeCube L' xV mV y t) → ∑ t ∈ T, foError (s / 8) σ y t η ≤ S) →
      ∀ r : ℕ, r ≤ 4 → ∀ (y : Vec d) (l : ℤ), IsFoInner r L' xV mV y l →
      ∀ k : ℤ, L' ≤ k → k ≤ mV → ∀ (v : H1Function (cube xV mV)) (g : Vec d → Vec d) (θ : ℝ),
      IsDivFormWeakSolutionOn η (cube xV mV) v g →
      (∀ t ∈ Finset.Icc l (mV - 2), HasFoAmplitude σ s θ y t k g) →
      ∀ hv : MemLp v.toFun 2 (volume.restrict (cube y l)),
        let R := C * (cubeOscillation (cube y (mV - 2)) (mV - 2) v.toFun +
          θ * (1 + ((mV : ℝ) - L') + (3 : ℝ) ^ (s * max (((mV - 2 : ℤ) : ℝ) - k) 0) * S))
        cubeOscillation (cube y l) l v.toFun +
            vecNorm (affineSlope (cube y l) (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
              (hv.toLp v.toFun)) ≤ R ∧
          (l ≤ mV - 4 → foEnergy σ ν (cube y l) v.grad ≤ R) := by
  obtain ⟨C, εbar, hC, hε, hε1, H⟩ := fo_propagation_forced_chain d hd hs hs8
  refine ⟨C, εbar, hC, hε, hε1, ?_⟩
  intro L' xV mV η hη ν hν hsymm σ hσ hsmall S hS hchain r hr y l hU k hLk hk v g θ hveq hamp hv R
  have hl : l ≤ mV - 2 := hU.2.1
  have hin : ∀ t ∈ Finset.Icc l (mV - 2), IsFoInner r L' xV mV y t := fun t ht ↦
    hU.concentric hr (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2
  have htop : cube y (mV - 2) ⊆ cube xV mV :=
    (hin _ (Finset.mem_Icc.2 ⟨hl, le_rfl⟩)).1.2.2.2
  have hopen := (compare_cube_domain y (mV - 2)).1.isOpen
  have hsum : ∑ t ∈ Finset.Icc l (mV - 2), foError (s / 8) σ y t η ≤ S :=
    hchain y _ fun t ht ↦ (hin t ht).1
  have h := H xV mV k hk y l (mV - 2) hl htop η hη ν hν hsymm σ hσ (v.restrict hopen htop) g θ
    (isDivFormWeakSolutionOn_restrict hopen htop hveq) hamp (hsum.trans hS) fun t ht hkt z hz ↦
      hsmall _ _ (foGood_lattice_cellIndex (hin t ht).1 hLk hkt hz)
  dsimp only at h
  have hI : l ∈ Finset.Icc l (mV - 2) := Finset.mem_Icc.2 ⟨le_rfl, hl⟩
  have hθ : 0 ≤ θ := by
    obtain ⟨-, -, ha, -⟩ := hamp l hI
    exact le_trans (add_nonneg (mul_nonneg (inv_nonneg.2 hσ.le)
      (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _))
      (mul_nonneg (Real.rpow_nonneg zero_le_three _) (foForcing_nonneg hσ.le ..))) ha
  have hR : C * (cubeOscillation (cube y (mV - 2)) (mV - 2) v.toFun +
      θ * (1 + ((mV - 2 : ℤ) : ℝ) - l + (3 : ℝ) ^ (s * max (((mV - 2 : ℤ) : ℝ) - k) 0) *
        ∑ t ∈ Finset.Icc l (mV - 2), foError (s / 8) σ y t η)) ≤ R := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add ?_ (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg zero_le_three _))) hθ))
      hC.le
    have h1 : (L' : ℝ) ≤ l := by exact_mod_cast hU.1.1
    push_cast
    linarith only [h1]
  have h' := h.trans hR
  have hmax : ∀ t : {t // t ∈ Finset.Icc l (mV - 2)},
      0 ≤ cubeOscillation (cube y t) t v.toFun := fun t ↦
    mul_nonneg (zpow_nonneg zero_le_three _)
      (Algsuperdiff.Section4.Support.normalizedL2On_nonneg _ _)
  have hE0 : (0 : ℝ) ≤ (Finset.Icc l (mV - 2)).sup' ⟨l, hI⟩ fun t ↦
      if t ≤ mV - 2 - 2 then foEnergy σ ν (cube y t) v.grad else 0 := by
    refine Finset.le_sup'_of_le _ (Finset.mem_Icc.2 ⟨hl, le_rfl⟩) ?_
    exact (ite_eq_right (show ¬ mV - 2 ≤ mV - 2 - 2 by omega)).ge
  refine ⟨?_, fun hl4 ↦ ?_⟩
  · refine le_trans ?_ ((le_add_of_nonneg_right hE0).trans h')
    exact Finset.le_sup'_of_le _ (Finset.mem_attach _ ⟨l, hI⟩) le_rfl
  · refine le_trans ?_ ((le_add_of_nonneg_left ?_).trans h')
    · exact Finset.le_sup'_of_le _ hI (ite_eq_left (show l ≤ mV - 2 - 2 by omega)).ge
    · refine Finset.le_sup'_of_le _ (Finset.mem_attach _ ⟨l, hI⟩) ?_
      exact add_nonneg (hmax _) (vecNorm_nonneg _)

end AnomalousScaling.FirstOrder
