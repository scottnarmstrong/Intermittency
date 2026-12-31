module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Block.Decoupling.Apply
public import IntermittentField.Frozen.Defs.Design
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Frozen.coarse_slope_decoupling_indep
import AnomalousScaling.Frozen.neZero_of_model
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Decoupling.Core
import IntermittentField.Block.Decoupling.Lower
import IntermittentField.Block.Decoupling.Slot
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Block.Remainders.Main
import IntermittentField.Frozen.structureFn_eq_structureFunction
import IntermittentField.Block.Objects.Scales
import IntermittentField.Frozen.block_mean_startup

/-! # Decoupling for a general design and a random element (Lemma 7.3)

`04:74–79`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

theorem bkdec_decoupling (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m →
      ∀ hD : ∀ j, D.slot j + 2 ≤ L',
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
        (Θ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
          ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' →
          (Fin r → Mat d) × Mat d → Fin r → Mat d) (AΘ LΘ : ℝ), 0 ≤ AΘ → 0 ≤ LΘ →
        (∀ i x Tq, Measurable fun q : Ω' × ((Fin r → Mat d) × Mat d) ↦ Θ i x Tq q.1 q.2) →
        (∀ i x Tq ω' p, Real.sqrt (∑ j, matInner (Θ i x Tq ω' p j) (Θ i x Tq ω' p j)) ≤ AΘ) →
        (∀ i x Tq ω' U A A', Real.sqrt (∑ j, matInner (Θ i x Tq ω' (U, A) j - Θ i x Tq ω' (U, A') j)
            (Θ i x Tq ω' (U, A) j - Θ i x Tq ω' (U, A') j)) ≤
          LΘ * Real.sqrt (∑ j, matInner (U j) (U j)) * matrixOperatorNorm (A - A')) →
        let Ui : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
            ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → (ℤ → ShellField d) →
            Fin r → Mat d :=
          fun i x Tq ω j ↦ (meanFactor M L)⁻¹ • cubeMatrix M.nu_pos L'
            (latticePt D.ambient i.2) (cube (latticePt D.ambient x +
              latticePt (D.slot j) (Tq j : Fin d → ℤ)) (D.slot j)) ω
        let F : (ℤ → ShellField d) × Ω' → ℝ := fun z ↦
          pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) fun i x ↦
            ∑' Tq, (D.law Tq).toReal * ∑ j, matInner
              (Θ i.1 x.1 Tq z.2 (Ui i.1 x.1 Tq z.1,
                bkobjP M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1) j)
              (Ui i.1 x.1 Tq z.1 j *
                (bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1 -
                  ∫ ω', bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω'
                    ∂M.P.toMeasure))
        Integrable F (M.P.toMeasure.prod μ') ∧
          ENNReal.ofReal |∫ z, F z ∂(M.P.toMeasure.prod μ')| ≤
            ENNReal.ofReal (C * K * γ * (AΘ + LΘ)) *
              ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) := by
  obtain ⟨J₁a, hAZ⟩ := coarse_slope_decoupling_indep d hd cstar hcstar κ hκ
  obtain ⟨cA, γhat, Hstar, hcA, hcA1, hγhat, hγhat1, hHstar, hAM⟩ :=
    bkobj_almostMonotone d hd cstar hcstar κ hκ
  obtain ⟨J₁l, hlow⟩ := bkdec_structureFn_lower d hd cstar hcstar κ hκ
  obtain ⟨J₁s, hstart⟩ := block_mean_startup d hd cstar hcstar κ hκ
  refine ⟨Hstar, hHstar, max (max J₁a J₁l) J₁s, fun J j₀ j₁ hJ₁ hJ1 hj₀ hj₁ ↦ ?_⟩
  have hJa : J₁a ≤ J := (le_max_left _ _).trans ((le_max_left _ _).trans hJ₁)
  have hJl : J₁l ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₁)
  have hJs : J₁s ≤ J := (le_max_right _ _).trans hJ₁
  obtain ⟨C₀, c₀, hC₀, hc₀, hc₀1, hAZ'⟩ := hAZ J j₀ j₁ hJa (by omega) hj₁
  obtain ⟨γ₀, hγ₀, hγ₀1, hAZ''⟩ := hAZ' (min c₀ cA) (lt_min hc₀ hcA) (min_le_left _ _)
  obtain ⟨γl, hγl, hlow'⟩ := hlow J j₀ j₁ hJl hJ1 hj₀ hj₁
  obtain ⟨Cs, γs, hγs, hstart'⟩ := hstart J j₀ j₁ hJs hJ1 hj₀ hj₁
  obtain ⟨γ₁, hγ₁, hthr⟩ := bkfac_window hκ.1 (lt_min hc₀ hcA)
  refine ⟨12 * d ^ 2 * C₀, min (min (min γ₀ γhat) (min γ₁ γl)) γs,
    lt_min (lt_min (lt_min hγ₀ hγhat) (lt_min hγ₁ hγl)) hγs, ?_⟩
  intro R hR γ hγ hγle hH M hM hrot nflat hflat m hm
  have hγ₀le : γ ≤ γ₀ :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγhatle : γ ≤ γhat :=
    hγle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγ₁le : γ ≤ γ₁ :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγlle : γ ≤ γl :=
    hγle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγsle : γ ≤ γs := hγle.trans (min_le_right _ _)
  have hh1 : 1 ≤ blockLength κ γ := by
    have : 1 ≤ Hstar * (1 + R) := by nlinarith
    exact_mod_cast this.trans hH
  have hrange := hthr γ hγ hγ₁le
  have hp : 2 ≤ cA * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hrange.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (mul_nonneg hγ.le (by positivity)) _))
  have hEq : blockLength κ M.gamma = blockLength κ γ := by rw [hM.1]
  have := neZero_of_model M
  have hbm : (3 : ℝ) / 4 ≤ meanFactor M (m - blockLength κ γ) := by
    obtain ⟨-, hb1, hb2, -⟩ := hstart' γ hγ hγsle M hM hrot (m - blockLength κ γ) 0
      (m - blockLength κ γ - 2) (by omega)
    have := abs_le.1 (hb1.trans hb2)
    linarith
  intro h L L' e' he' r D K hK hflatD hamb hD Ω' _ μ' _ Θ AΘ LΘ hA0 hL0 hΘm hΘA hΘL Ui F
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hj₀h : 0 ≤ (j₀ : ℤ) * h := mul_nonneg (by positivity) (by omega)
  have hJh : 0 ≤ (J : ℤ) * h := mul_nonneg (by positivity) (by omega)
  have hj₁h : (j₁ : ℤ) * h = j₀ * h + J * h + h := by rw [hj₁]; push_cast; ring
  have hs : ∀ k, D.slot k + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := fun k ↦ ⟨hD k, by omega, by omega⟩
  have ha : D.ambient + 2 ≤ L' := by omega
  have hamb' : D.ambient + 2 + j₁ * blockLength κ γ ≤ m := hamb
  have hbk : ∀ k : Fin r, ∃ (rr : Fin (blockLength κ M.gamma).toNat) (bb : ℕ), j₁ ≤ bb ∧
      m = residueScale (D.slot k) (blockLength κ M.gamma) rr bb ∧
      L = residueScale (D.slot k) (blockLength κ M.gamma) rr ((bb : ℤ) - 1) ∧
      L' = residueScale (D.slot k) (blockLength κ M.gamma) rr ((bb : ℤ) - 1 - j₀) := fun k ↦ by
    obtain ⟨rr, bb, h1, h2, h3, h4⟩ := bkobj_residue (h := blockLength κ M.gamma) (j₀ := j₀) (j₁ := j₁)
      (by omega) (n := D.slot k) (m := m) (by rw [hEq]; have := D.slot_le k; omega)
    exact ⟨rr, bb, h1, h2, by rw [← h3, hEq], by rw [← h4, hEq]⟩
  choose rr bb hbj hmb hLb hL'b using hbk
  have hAMk : ∀ k α, AlmostMonotone M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 κ (rr k) 2
      (bb k - 1) := fun k α ↦
    hAM R hR γ hγ hγhatle hH M hM hrot nflat hflat hp (D.slot k) (hflatD k) _ _
      (bkrem_vecNorm_single α) (bkrem_vecNorm_single α) (rr k) _
  have hSF : ∀ k α, 1 / 8 ≤
      (structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L').toReal ∧
      structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L' < ⊤ := by
    intro k α
    have hbk' := hbj k
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a' : ℤ) = (bb k : ℤ) - 1 - j₀ := ⟨bb k - 1 - j₀, by omega⟩
    have hL'e : L' = D.slot k + 2 + (rr k : ℕ) + a' * blockLength κ M.gamma := by
      rw [hL'b k, ← ha', residueScale]
    obtain ⟨-, hfin, -, -⟩ := hAMk k α a' a' le_rfl (by omega)
    obtain ⟨-, -, -, h4⟩ := hAMk k α 0 a' (Nat.zero_le _) (by omega)
    rw [← hL'e] at hfin h4
    have hlo := hlow' γ hγ hγlle M hM hrot (D.slot k) (Pi.single α 1) (bkrem_vecNorm_single α)
    rw [structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ₀le.trans hγ₀1⟩ M hM hrot
      (D.slot k) (Pi.single α 1) (Pi.single α 1) (bkrem_vecNorm_single α)
      (bkrem_vecNorm_single α) 2 le_rfl (D.slot k + 2) le_rfl] at hlo
    refine ⟨?_, hfin⟩
    have h5 := hlo.trans h4
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    linarith
  obtain ⟨S, hSdef⟩ : ∃ S : Fin r → Fin d → ℝ, ∀ k α,
      S k α = (structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L').toReal :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hS : ∀ k α, 1 / 8 ≤ S k α := fun k α ↦ by
    rw [hSdef]
    exact (hSF k α).1
  have hFz (z : (ℤ → ShellField d) × Ω') := dc_F_eq hs ha Θ z Ui fun _ _ _ _ _ ↦ rfl
  by_cases hzero : ∀ (i : pairIndex d D.ambient L' L m) (z : (ℤ → ShellField d) × Ω') (A : Mat d),
      dcPsi (fun t ↦ (D.law t).toReal) (dcU D ha i.1 (dcG M D hs ha i z.1) (meanFactor M L))
        (fun x t p ↦ Θ i.1 x.1 t z.2 p) A = 0
  · exact dc_zero _ F (fun z ↦ (hFz z).trans (by
      simp only [hzero, dc_matInner_zero_left, finsum_zero, zero_div])) _
  have hr : 0 < r := by
    by_contra h
    have : IsEmpty (Fin r) := ⟨fun k ↦ absurd k.2 (by omega)⟩
    exact hzero fun i z A ↦ dcPsi_of_isEmpty _ _ _ A
  have hAΘ : 0 < AΘ + LΘ := by
    by_contra h
    have : AΘ = 0 := by linarith [not_lt.1 h]
    exact hzero fun i z A ↦ dcPsi_eq_zero (fun t ↦ ENNReal.toReal_nonneg) _
      (fun x t p ↦ (hΘA _ _ _ _ _).trans this.le) A
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 6 * K * (AΘ + LΘ) := ⟨_, rfl⟩
  have hE : 0 < E := by rw [hEdef]; have : 0 < K := by linarith [hK.1]
                        positivity
  have hEA : 6 * K * AΘ ≤ E := by rw [hEdef]; nlinarith [mul_nonneg hK0 hL0]
  have hEL : 6 * K * LΘ ≤ E := by rw [hEdef]; nlinarith [mul_nonneg hK0 hA0]
  have hAZk : ∀ k α, Integrable (dcGk M D hs ha (meanFactor M L) S E Θ k α)
      (M.P.toMeasure.prod μ') ∧
      |∫ z, dcGk M D hs ha (meanFactor M L) S E Θ k α z ∂(M.P.toMeasure.prod μ')| ≤
        C₀ * 2 * γ * S k α := fun k α ↦ by
    have h := hAZ'' γ 2 ⟨hγ, hγ₀le, le_rfl, hrange⟩ M hM hrot (D.slot k) (Pi.single α 1)
      (Pi.single α 1) (bkrem_vecNorm_single α) (bkrem_vecNorm_single α) (rr k) (bb k) (hbj k)
      (hAMk k α) m L L' (hmb k) (hLb k) (hL'b k) (hs k) Ω' μ'
      (fun ι z A ↦ dcPhiAt M D hs ha (meanFactor M L) S E Θ k α
        ((dcPairEquiv (D.slot_le k) ha (hs k).2.1).symm ι) z A)
      (fun ι A ↦ dc_phi_measurable hΘm k α ι A)
      (fun ι ↦ Filter.Eventually.of_forall fun z A A' ↦
        dc_phi_bounds hK hbm hS hA0 hL0 hΘA hΘL hEA hEL hE k α (hSdef k α) ι z A A')
    obtain ⟨h1, h2⟩ := h
    simp only [dc_slot_eq] at h1 h2
    exact ⟨h1, by rw [hSdef k α]; exact h2⟩
  obtain ⟨hI, hB⟩ := dc_core (M := M) (D := D) (hs := hs) (ha := ha) (b := meanFactor M L) (Θ := Θ) hS hE _ F
    (fun z ↦ hFz z) (C₀ * 2 * γ) hAZk
  refine ⟨hI, ?_⟩
  have hfin := dc_final (x := |∫ z, F z ∂(M.P.toMeasure.prod μ')|) (E := E) (c := C₀ * 2 * γ)
    (by positivity) hE.le hB
    (fun k α ↦ structureFunction M (D.slot k) (Pi.single α 1) (Pi.single α 1) 2 L')
    (fun k ↦ structureFn M e' 2 L' (D.slot k) (hD k)) hSdef (fun k α ↦ (hSF k α).2)
    (fun k α ↦ by
      rw [← structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ₀le.trans hγ₀1⟩ M hM hrot
        (D.slot k) (Pi.single α 1) (Pi.single α 1) (bkrem_vecNorm_single α)
        (bkrem_vecNorm_single α) 2 le_rfl L' (hD k)]
      exact bkrem_structureFn_single_le hd hcstar M hM hrot (hD k) e' he' α)
  convert hfin using 3
  rw [hEdef]; ring

end IntermittentField
