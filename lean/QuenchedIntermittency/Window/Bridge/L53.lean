module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Decomposition
import AnomalousScaling.Weighted.Leaf.Lemma
import AnomalousScaling.Weighted.Split.Lemma
import AnomalousScaling.Weighted.Sigma.Independence
import IntermittentField.Exponents.Maximal.Sigma
import QuenchedIntermittency.Moments.Window.Max.Root

/-!
# Lemma 5.3: conditional size at the root

`sections/03-moments.tex:53–67`. The AZ child splits supply admissible decompositions, and the
conditional size estimate holds for every such choice, including for conditioning on a separated
Borel region.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

open Classical in
/-- Lemma 5.3, the conditional second moment of the size at the root of an AZ tree. -/
theorem qib2_condLExp_windowSize_sq_le (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (hNstar : 1 ≤ Nstar) {s₀ CX δcnt ε₀ cb cT : ℝ}
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) (hCX : 1 ≤ CX) (hδ : δcnt ∈ Set.Ioc 0 1)
    (hε : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hcb : cb ∈ Set.Ioc 0 1) (hcT : cT ∈ Set.Ioc 0 cb) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ D₀ ≥ (3 : ℕ), ∀ D ≥ D₀, ∃ Ct₀ ≥ (1 : ℝ), ∀ Ct ≥ Ct₀,
    ∃ c₀ Csplit βsplit : ℝ, c₀ ∈ Set.Ioc 0 1 ∧ 0 < Csplit ∧ 0 < βsplit ∧
    ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc 0 (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∃ ς : ℝ, 0 < ς ∧ ς ≤ Csplit * γ ^ βsplit ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, ∀ r b : ℕ,
      let h := (blockLength κ γ).toNat
      r < h →
      ∀ V : Window d, V.scale = residueScale n h r b →
      ∀ cv : ℤ, ∀ T : Finset ℤ, IsRoot h Nstar V cv T → IsAdapted n h r b T →
      ∀ top : ℤ, V.scale ≤ top →
      ∀ ι : PureIndex RootAtom, ι.factors.length ≤ D → ι.rate ≤ 32 →
        let aStar := 32
        let σ := sigmaBar M
        let rs := rStar cT cstar γ h
        let ρ := radiusProfile Ct p γ rs
        let P := ι.profile CX ρ
        let Y := ι.eval (rootCountExp M.nu σ CX δcnt ε₀ h T V cv)
          (rootError M.nu M.gamma σ V cv s₀ rs)
        let Q := fun z ↦ childWeight M.nu M.gamma σ cb (thetaOne cT cstar γ h) h
          (childWindow h V z)
        let Qbar := childWeightBound d γ h
        let q := ENNReal.ofReal (4 * p)
        let S := if V.scale = bottomScale n h r b then ∅
          else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset
        let Splits := {E : ∀ (z : S) (a : Fin 3),
            RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T V cv z s₀ rs D aStar
              (fun ω ↦ Y ω * Q z a ω) |
          ∀ z a, (a = 2 → (E z a).free = fun _ ↦ 0) ∧
            eLpNorm (E z a).free q (completedLaw M) ≤ Qbar a * P ∧
            (∑ j, eLpNorm (fun ω ↦ (E z a).mult j ω * (E z a).selectedProfile CX ρ j ω) q
              (completedLaw M)) ≤ ENNReal.ofReal ς * Qbar a * P}
        Nonempty Splits ∧ ∀ E : Splits,
          let Ξ := windowSize (completedLaw M) (outsideSigma M V) p P Y Finset.univ fun z ↦
            childSize (completedLaw M) (outsideSigma M V) p CX ρ (ENNReal.ofReal ς) P Qbar (E.val z)
          (∀ G ≤ outsideSigma M V,
            @Indep _ (localSigma M V cv) G (completedSigma M) (completedLaw M) →
            ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) ∧
          (cv = V.scale → ∀ B : Set (Vec d), MeasurableSet B →
            (∀ y ∈ V.nbhd (rhoC d + 3), ∀ z ∈ B,
              Real.sqrt d * (3 : ℝ) ^ V.scale ≤ vecNorm (y - z)) →
            let G := sigmaGT M V.scale ⊔ sigmaLE M V.scale B
            ∀ᵐ ω ∂completedLaw M, condLExp G (completedLaw M) (fun η ↦ Ξ η ^ (2 : ℝ)) ω ≤ 8) := by
  let _ : NeZero d := ⟨by omega⟩
  let Estar := splitRareExponent d CX 32
  obtain ⟨N, hNs, hN4⟩ :=
    leaf_choose_threshold_power (κ := κ) (E := Estar) hs₀.1
  refine ⟨max 3 (2 * N), le_max_left .., fun D hD ↦ ?_⟩
  obtain ⟨Cs, hCs, split⟩ := exists_weighted_child_split d hd hcstar hκ hs₀ hCX hδ hε
    Nstar 32 D N hNstar ((le_max_right ..).trans hD) (Estar := Estar) le_rfl hNs hN4
  have hεhalf : ε₀ ∈ Set.Ioc 0 (1 / 2) := ⟨hε.1, hε.2.trans (by norm_num)⟩
  obtain ⟨Cr, γr, hCr, hγr, root⟩ := qiwinA_conditional_size_root d hd hcstar.1 hκ.1
    hs₀ hεhalf hδ (zero_le_one.trans hCX) D 32
  refine ⟨max Cs Cr, hCs.trans (le_max_left ..), fun Ct hCt ↦ ?_⟩
  have hcT₁ : cT ∈ Set.Ioc 0 1 := ⟨hcT.1, hcT.2.trans hcb.2⟩
  obtain ⟨Csplit, βsplit, c₀, hCsplit, hβsplit, hc₀, split⟩ :=
    split ((le_max_left ..).trans hCt) hcT₁ hcb
  refine ⟨c₀, Csplit, βsplit, hc₀, hCsplit, hβsplit, fun c hc ↦ ?_⟩
  obtain ⟨γs, hγs, split⟩ := split c hc
  refine ⟨min γs γr, ⟨lt_min hγs.1 hγr.1, (min_le_left ..).trans hγs.2⟩, ?_⟩
  intro γ p hr
  have hrs : (γ, p) ∈ admissibleRange κ c γs :=
    ⟨hr.1, hr.2.1.trans (min_le_left ..), hr.2.2⟩
  have hrr : (γ, p) ∈ admissibleRange κ c γr :=
    ⟨hr.1, hr.2.1.trans (min_le_right ..), hr.2.2⟩
  have hlen : 0 ≤ blockLength κ γ :=
    Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
  have hh : (((blockLength κ γ).toNat : ℕ) : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg hlen
  obtain ⟨ςs, _, hςs, split⟩ := split hrs (blockLength κ γ).toNat hh
  -- The positive upper bound is also admissible for each split.
  let ς := Csplit * γ ^ βsplit
  refine ⟨ς, mul_pos hCsplit (Real.rpow_pos_of_pos hr.1 _), le_rfl, ?_⟩
  intro M hM hrot n r b h _ V hV cv T hroot hadapt _ _ ι hι hrate
    aStar σ rs ρ P Y Q Qbar q S Splits
  constructor
  · have existsSplit (z : S) (a : Fin 3) :
        ∃ E : RootDecomposition M M.nu M.gamma σ CX δcnt ε₀ h T V cv z s₀ rs D aStar
            (fun ω ↦ Y ω * Q z a ω),
          (a = 2 → E.free = fun _ ↦ 0) ∧ eLpNorm E.free q (completedLaw M) ≤ Qbar a * P ∧
          (∑ j, eLpNorm (fun ω ↦ E.mult j ω * E.selectedProfile CX ρ j ω) q
            (completedLaw M)) ≤ ENNReal.ofReal ς * Qbar a * P := by
      have hz := z.property
      change z.val ∈ (if V.scale = bottomScale n h r b then ∅
        else (finite_cellIndex_window (d := d) (show (0 : ℤ) ≤ h by omega)).toFinset) at hz
      split_ifs at hz with hbot
      · exact (Finset.notMem_empty _ hz).elim
      have hb : 2 ≤ b := by
        by_contra! hb
        exact hbot (by simpa only [bottomScale, min_eq_left (show b ≤ 1 by omega)] using hV)
      have hscale : V.scale - (h : ℤ) = residueScale n h r (↑(b - 1 : ℕ) : ℤ) := by
        rw [hV, residueScale, residueScale, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one]
        ring
      have hn : n + 2 ≤ V.scale - (h : ℤ) := by
        rw [hscale, residueScale]
        exact (le_add_of_nonneg_right (Int.natCast_nonneg r)).trans
          (le_add_of_nonneg_right (by positivity))
      have hzT : (childWindow h V z).scale ∈ T := by
        change V.scale - (h : ℤ) ∈ T
        rw [hscale]
        exact hadapt.1 (b - 1) (by omega) (by omega)
      obtain ⟨E, hzero, hfree, hmult⟩ :=
        (split M hM hrot T V cv hroot n hn z.val ((Set.Finite.mem_toFinset _).1 hz)
          hzT ι hι hrate).2.2 a
      exact ⟨E, hzero, hfree, hmult.trans
        (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hςs) le_rfl) le_rfl)⟩
    choose E hE using existsSplit
    exact ⟨⟨E, hE⟩⟩
  intro E Ξ
  have hbound := root (hc.2.trans hc₀.2) hrr M hM hrot hcT.1 ((le_max_right ..).trans hCt)
    h hh T V cv hroot.1 ι hι hrate (ENNReal.ofReal ς) Qbar
    (Finset.univ : Finset S) Subtype.val E.val
    (fun z _ a ↦ (E.property z a).2.1) (fun z _ a ↦ (E.property z a).2.2)
  refine ⟨hbound, ?_⟩
  rintro rfl B hB hdist
  have hρ : rho2 d < rhoC d + 3 := by unfold rhoC; linarith
  have hBfar : B ⊆ (closure (V.nbhd (rho2 d)))ᶜ := by
    intro z hz hclose
    have hpos : 0 < Real.sqrt d * (3 : ℝ) ^ V.scale :=
      mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d))) (by positivity)
    have hsep := hdist z (V.closure_nbhd_subset hρ hclose) z hz
    rw [sub_self, show vecNorm (0 : Vec d) = 0 from norm_zero] at hsep
    exact hpos.not_ge hsep
  have hind := exmax_indep_sigma M hM.2.2 V.scale
    (wtIsOpen_nbhd V (rhoC d + 3)).measurableSet hB hdist
  exact hbound _ (sup_le_sup le_rfl (wtSigmaLE_mono M le_rfl hBfar))
    ((Indep_iff _ _ _).2 ((Indep_iff _ _ _).1 hind))

end QuenchedIntermittency
