module

public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Weighted.Split.Rare
import AnomalousScaling.Ext.HighOrder.Tree.PureFactor
import AnomalousScaling.Weighted.Basic.Means
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Moments.Cells
import AnomalousScaling.Weighted.Moments.Pure
import AnomalousScaling.Weighted.Moments.Normalization

/-! # The weighted moments theorem at high orders and in the common pressure range -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- AZ Theorem 8.2 at the orders with `√(pγ) ≤ γ ^ β`, with the running maximum of the structure
functions in place of almost monotonicity: the bare and weighted moments of the maximal observable,
those of the cell matrices, and the pure factors, with common thresholds. The constant `C` depends
on `d` and `cstar` only. -/
theorem t_wt_moments_of_rarePower :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ {cstar : ℝ}, cstar ∈ Set.Ioc 0 (3 / 2) →
  ∃ Cδ₀ cb C : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧ 1 ≤ C ∧
  ∀ {κ β : ℝ}, κ ∈ Set.Ioo (2 / 3) 1 → β ∈ Set.Ioc 0 (1 / 4) →
  ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∀ (Estar : ℝ) (N D : ℕ), splitRareExponent d CX aStar ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    Estar * κ / Real.log 3 + 20 < β * N → Estar / Real.log 3 + 2 < (N : ℝ) / 4 →
    2 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, γ ∈ Set.Ioc 0 γ₀ → 1 ≤ p → Real.sqrt (p * γ) ≤ γ ^ β →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let ρ := radiusProfile Ct p M.gamma rs
  (∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin h) (b : ℕ) (V : Window d),
      V.scale = residueScale n (blockLength κ M.gamma) r b →
      let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
      let Smax := max (structureFunction M n e e' p (n + 2))
        ((Finset.range b).sup fun a ↦
          structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a))
      (∫⁻ ω, S ω ∂M.P.toMeasure) ≤ ENNReal.ofReal (C ^ p * normalization e' p) * Smax ∧
      ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
        (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
        (∀ α, (E.index α).factors.length ≤ D ∧ (E.index α).rate ≤ aStar) →
        ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
          (ENNReal.ofReal C * E.norm CX ρ (ENNReal.ofReal (2 * p))) ^ p * Smax ∧
        ∀ (z : Fin d → ℤ) (hl : n + 2 ≤ V.scale), (V.rot : Mat d) = 1 →
          V.centre = (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) →
          ∫⁻ ω, Y ω ^ p * ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω)
              ∂completedLaw M ≤
            (ENNReal.ofReal C * E.norm CX ρ (ENNReal.ofReal (2 * p))) ^ p * Smax) ∧
  (∀ (T : Finset ℤ) (V : Window d) (cV : ℤ), V.scale ≤ cV →
    ∀ i : PureIndex RootAtom, i.factors.length ≤ D → i.rate ≤ aStar →
      eLpNorm (i.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
          (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs))
        (ENNReal.ofReal (4 * p)) (completedLaw M) ≤ i.profile CX ρ) := by
  intro d _ hd cstar hcstar
  obtain ⟨Cδ₀, cb, C₀, hCδ₀, hcb, hC₀, hroot⟩ := root_moments_of_rarePower hd hcstar
  obtain ⟨H, hH, hHaar⟩ := exists_normalization_bounds d
  let A := (d : ℝ) * chiConstant d
  let J := max H A
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg d)
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hJ : 1 ≤ J := hH.trans (le_max_left ..)
  have hC₀' := zero_le_one.trans hC₀
  refine ⟨Cδ₀, cb, C₀ * J, hCδ₀, hcb, one_le_mul_of_one_le_of_one_le hC₀ hJ, ?_⟩
  intro κ β hκ hβ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀ Estar N D hE hN
    hNβ hNcap hD
  obtain ⟨CfrR, hCfrR, hroot⟩ := hroot hκ hβ Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀
    hNstar hs₀ Estar N D hE hN hNβ hNcap hD
  obtain ⟨CfrP, γP, -, hγP, hpure⟩ := exists_eLpNorm_pureFactor_le_profile_of_rarePower d hd
    hcstar.1 hκ.1 hβ.1 hs₀ (ε₀ := ε₀) ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩ hδcnt
    (zero_le_one.trans hCX) D aStar
  refine ⟨max CfrR CfrP, hCfrR.trans (le_max_left ..), fun Ct hCt ↦ ?_⟩
  obtain ⟨γR, hγR, hroot⟩ := hroot Ct ((le_max_left ..).trans hCt)
  refine ⟨min γR γP, ⟨lt_min hγR.1 hγP.1, (min_le_left ..).trans hγR.2⟩, ?_⟩
  intro γ p hγ hp hpow M hM hR h rs ρ
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  refine ⟨?_, ?_⟩
  · intro n e e' he he' r b V hV S Smax
    obtain ⟨hbare, hweighted⟩ :=
      hroot γ p ⟨hγ.1, hγ.2.trans (min_le_left ..)⟩ hp hpow M hM hR n e e' he he' r b V hV
    refine ⟨hbare.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl), ?_⟩
    · have hn := (hHaar he' hp).1
      have hn₀ : 0 ≤ normalization e' p := (pos_of_mul_pos_right (zero_lt_one.trans_le hn)
        (Real.rpow_nonneg (zero_le_one.trans hH) p)).le
      rw [Real.mul_rpow hC₀' (zero_le_one.trans hJ), mul_assoc]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hC₀' _) (hn.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (zero_le_one.trans hH) (le_max_left ..) hp₀) hn₀))
    intro T cV hT hRootV ι _ Y E hE
    have hY := hweighted T cV hT hRootV ι Y E hE
    refine ⟨hY.trans (mul_le_mul' (ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right hC₀' hJ)) le_rfl) hp₀) le_rfl), fun z hl hrot hz ↦ ?_⟩
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (A ^ p) * (Y ω ^ p * S ω) ∂completedLaw M :=
        lintegral_mono fun ω ↦ (mul_le_mul' le_rfl (ofReal_windowCellMatrixMoment_le M.nu_pos
          (sigmaBar M) Cδ hl (Subtype.ext hrot) hz e' hp ω)).trans_eq (mul_left_comm _ _ _)
      _ ≤ ENNReal.ofReal A ^ p *
          ((ENNReal.ofReal C₀ * E.norm CX ρ (ENNReal.ofReal (2 * p))) ^ p * Smax) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_nonneg hA hp₀]
        exact mul_le_mul' le_rfl hY
      _ ≤ _ := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp₀, ← mul_assoc, ← ENNReal.ofReal_mul hA,
          mul_comm A]
        gcongr
        exact le_max_right ..
  · intro T V cV hcV i hi ha
    have hh : (h : ℤ) = blockLength κ γ := by
      rw [← hM.1]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg
        (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans hκ.1.le) (abs_nonneg _)))
    have hm := hpure ⟨hγ.1, hγ.2.trans (min_le_right ..)⟩ hp hpow M hM hR hcT.1
      ((le_max_right ..).trans hCt) h hh T V hcV i hi ha
    rwa [← hM.1] at hm

/-- All four clauses of AZ Theorem 8.2 with common thresholds in *The multifractal structure*'s
range. -/
theorem t_wt_moments_of_one_le :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar κ : ℝ, cstar ∈ Set.Ioc 0 (3 / 2) →
    κ ∈ Set.Ioo (2 / 3) 1 →
  ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
  ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
  ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
  ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
  ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
    Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
    max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
    2 ^ 12 * N ≤ D →
  ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
  ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
  ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
  ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  (∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (V : Window d),
      V.scale = residueScale n (blockLength κ M.gamma) r b →
      (∫⁻ ω, maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
          ∂M.P.toMeasure) ≤
        ENNReal.ofReal (C ^ p * normalization e' p) *
          max (structureFunction M n e e' p (n + 2))
            ((Finset.range b).sup fun a ↦
              structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a))) ∧
  (∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (K : ℝ), K ∈ Set.Icc 1 2 →
      AlmostMonotone M n e e' p κ r K b →
    ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r b →
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
      (0 < ∫⁻ ω, S ω ∂M.P.toMeasure ∧
        ∫⁻ ω, S ω ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p V.scale) ∧
      ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
        (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
        (∀ α, (E.index α).Admissible D aStar) →
        ∫⁻ ω, Y ω ^ p * S ω ∂completedLaw M ≤
          (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
              (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p *
            ∫⁻ ω, S ω ∂M.P.toMeasure) ∧
  (∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (K : ℝ), K ∈ Set.Icc 1 2 →
      AlmostMonotone M n e e' p κ r K b →
    ∀ (V : Window d) (z : Fin d → ℤ) (hl : n + 2 ≤ V.scale),
      V.scale = residueScale n (blockLength κ M.gamma) r b → (V.rot : Mat d) = 1 →
      V.centre = (3 : ℝ) ^ n • (fun i ↦ (z i : ℝ)) →
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      let Q := fun ω ↦ ENNReal.ofReal (windowCellMatrixMoment M.nu_pos hl z e' p ω)
      (0 < ∫⁻ ω, Q ω ∂M.P.toMeasure ∧
        ∫⁻ ω, Q ω ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p * normalization e' p) * structureFunction M n e e' p V.scale) ∧
      (∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
        ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
          (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
          (∀ α, (E.index α).Admissible D aStar) →
          ∫⁻ ω, Y ω ^ p * Q ω ∂completedLaw M ≤
            (ENNReal.ofReal C * E.norm CX (radiusProfile Ct p M.gamma rs)
                (ENNReal.ofReal (16 * ((D : ℝ) + 3) * p))) ^ p *
              ∫⁻ ω, Q ω ∂M.P.toMeasure) ∧
      ∫⁻ ω, Q ω ∂M.P.toMeasure = structureFunction M n e e' p V.scale) ∧
  (∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), 1 ≤ b →
    ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r b →
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r b T → IsRoot h Nstar V cV T →
      ∀ ι : PureIndex RootAtom, ι.factors.length ≤ D → ι.rate ≤ aStar →
        eLpNorm (ι.eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T V cV)
            (rootError M.nu M.gamma (sigmaBar M) V cV s₀ rs))
          (ENNReal.ofReal (4 * p)) (completedLaw M) ≤
          ι.profile CX (radiusProfile Ct p M.gamma rs)) := by
  intro d _ hd cstar κ hcstar hκ
  obtain ⟨CδA, hδA, HA⟩ := weightedMomentsA_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨CδB, cbB, hδB, hcbB, HB⟩ := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨cbC, hcbC, HC⟩ := t_wt_moments_c_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨cbD, hcbD, HD⟩ := weightedMomentsD_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨J, hJ, hnormal⟩ := exists_normalization_bounds d
  refine ⟨max CδA CδB, min cbB (min cbC cbD), hδA.trans (le_max_left ..),
    ⟨lt_min hcbB.1 (lt_min hcbC.1 hcbD.1), (min_le_left ..).trans hcbB.2⟩, ?_⟩
  intro Cδ hδ cT hcT ε₀ δcnt CX hε hδcnt hCX Nstar aStar s₀ hNstar hs₀
  obtain ⟨CA, cA, hCA, hcA, HA⟩ := HA Cδ ((le_max_left ..).trans hδ)
  obtain ⟨EB, HB⟩ := HB Cδ ((le_max_right ..).trans hδ) cT
    ⟨hcT.1, hcT.2.trans (min_le_left ..)⟩ ε₀ δcnt CX hε hδcnt hCX Nstar aStar s₀ hNstar hs₀
  have hcT' := hcT.2.trans (min_le_right ..)
  obtain ⟨EC, HC⟩ := HC cT ⟨hcT.1, hcT'.trans (min_le_left ..)⟩
    ε₀ δcnt CX hε hδcnt hCX Nstar aStar s₀ hNstar hs₀
  obtain ⟨ED, HD⟩ := HD cT ⟨hcT.1, hcT'.trans (min_le_right ..)⟩
    ε₀ δcnt CX hε hδcnt hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨max EB (max EC ED), fun Estar N D hE hNs hN4 hND ↦ ?_⟩
  obtain ⟨FB, hFB, HB⟩ := HB Estar N D ((le_max_left ..).trans hE) hNs hN4 hND
  have hE' := (le_max_right ..).trans hE
  obtain ⟨FC, hFC, HC⟩ := HC Estar N D ((le_max_left ..).trans hE') hNs hN4 hND
  obtain ⟨FD, hFD, HD⟩ := HD Estar N D ((le_max_right ..).trans hE') hNs hN4 hND
  refine ⟨max FB (max FC FD), hFB.trans (le_max_left ..), fun Ct hCt ↦ ?_⟩
  obtain ⟨CB, cB, hCB, hcB, HB⟩ := HB Ct ((le_max_left ..).trans hCt)
  have hCt' := (le_max_right ..).trans hCt
  obtain ⟨CC, cC, hCC, hcC, HC⟩ := HC Ct ((le_max_left ..).trans hCt')
  obtain ⟨cD, hcD, HD⟩ := HD Ct ((le_max_right ..).trans hCt')
  let C := max CA (max CB CC)
  have hC : 1 ≤ C := hCA.trans (le_max_left ..)
  refine ⟨C, min cA (min cB (min cC cD)), hC,
    ⟨lt_min hcA.1 (lt_min hcB.1 (lt_min hcC.1 hcD.1)), (min_le_left ..).trans hcA.2⟩, ?_⟩
  intro c hc
  obtain ⟨γA, hγA, HA⟩ := HA c ⟨hc.1, hc.2.trans (min_le_left ..)⟩
  have hc' := hc.2.trans (min_le_right ..)
  obtain ⟨γB, hγB, HB⟩ := HB c ⟨hc.1, hc'.trans (min_le_left ..)⟩
  have hc'' := hc'.trans (min_le_right ..)
  obtain ⟨γC, hγC, HC⟩ := HC c ⟨hc.1, hc''.trans (min_le_left ..)⟩
  obtain ⟨γD, hγD, HD⟩ := HD c ⟨hc.1, hc''.trans (min_le_right ..)⟩
  refine ⟨min γA (min γB (min γC γD)),
    ⟨lt_min hγA.1 (lt_min hγB.1 (lt_min hγC.1 hγD.1)), (min_le_left ..).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hR
  have hp : 1 ≤ p := hr.2.2.1
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have subrange (g : ℝ) (hg : γ ≤ g) : (γ, p) ∈ pressureRange κ c g := ⟨hr.1, hg, hr.2.2⟩
  have hγ' := hr.2.1.trans (min_le_right ..)
  have hγ'' := hγ'.trans (min_le_right ..)
  have HAu := HA γ p (subrange _ (hr.2.1.trans (min_le_left ..))) M hM hR
  have HBu := HB γ p (subrange _ (hγ'.trans (min_le_left ..))) M hM hR
  have HCu := HC γ p (subrange _ (hγ''.trans (min_le_left ..))) M hM hR
  have HDu := HD γ p hr.1 (hγ''.trans (min_le_right ..)) hp hr.2.2.2 M hM hR
  have hNorm {e' : Vec d} (he' : vecNorm e' = 1) :
      0 ≤ normalization e' p :=
    (pos_of_mul_pos_right (zero_lt_one.trans_le (hnormal he' hp).1)
      (Real.rpow_nonneg (zero_le_one.trans hJ) _)).le
  have hCoeff {X : ℝ} (hX : 1 ≤ X) (hXC : X ≤ C) {e' : Vec d} (he' : vecNorm e' = 1) :
      ENNReal.ofReal (X ^ p * normalization e' p) ≤ ENNReal.ofReal (C ^ p * normalization e' p) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (zero_le_one.trans hX) hXC hp₀) (hNorm he'))
  have hWeight {X : ℝ} (hXC : X ≤ C) (a : ℝ≥0∞) :
      (ENNReal.ofReal X * a) ^ p ≤ (ENNReal.ofReal C * a) ^ p :=
    ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.ofReal_le_ofReal hXC) le_rfl) hp₀
  refine ⟨?_, ?_, ?_, HDu⟩
  · intro n e e' he he' r b V hV
    exact (HAu n e e' he he' r b V hV).trans (mul_le_mul' (hCoeff hCA (le_max_left ..) he') le_rfl)
  · intro n e e' he he' r b K hK hmono V hV
    obtain ⟨⟨hpos, hbare⟩, hwt⟩ := HBu n e e' he he' r b K hK hmono V hV
    have hBC : CB ≤ C := (le_max_left ..).trans (le_max_right ..)
    refine ⟨⟨hpos, hbare.trans (mul_le_mul' (hCoeff hCB hBC he') le_rfl)⟩, ?_⟩
    intro T cV hT hRoot ι _ Y E hE
    exact (hwt T cV hT hRoot ι Y E hE).trans (mul_le_mul' (hWeight hBC _) le_rfl)
  · intro n e e' he he' r b K hK hmono V z hl hV hrot hz
    obtain ⟨⟨hpos, hbare⟩, hwt, hmean⟩ := HCu n e e' he he' r b K hK hmono V z hl hV hrot hz
    have hCC' : CC ≤ C := (le_max_right ..).trans (le_max_right ..)
    refine ⟨⟨hpos, hbare.trans (mul_le_mul' (hCoeff hCC hCC' he') le_rfl)⟩, ?_, hmean⟩
    intro T cV hT hRoot ι _ Y E hE
    exact (hwt T cV hT hRoot ι Y E hE).trans (mul_le_mul' (hWeight hCC' _) le_rfl)

end AnomalousScaling.Weighted
