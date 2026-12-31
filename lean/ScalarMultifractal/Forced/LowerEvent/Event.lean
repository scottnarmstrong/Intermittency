module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.RegAB.Triple
public import QuenchedIntermittency.Lower.Bad.Path
public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box
import QuenchedIntermittency.Lower.Bad.Assembly
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.Event
import QuenchedIntermittency.Lower.Main.Interior
import ScalarMultifractal.Forced.LowerEvent.Discarded
import ScalarMultifractal.Forced.SmallEnergy.Main

/-! # The event of the lower bound (Lemma 13.5(a))

Source: `sections/14-forced.tex:137-147`, for a finite top `K`. On the event `G` the bad cells have
small volume and the energy of every solution on `3^{m'} y + □_{m'+1}`, with any load of finite
Hölder seminorm, is small on the boundary layer and on the bad cells. The event is chosen before the
solution and the load, and its probability is bounded uniformly in `K`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- **Small cubes and small bad volume give the event.** `good` is any family of cell events whose
bad region has the volume tail of *Quenched intermittency*, Step 3. -/
private theorem exists_energy_event (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ Cα C₁ Γ : ℝ, 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 0 < Γ ∧ ∀ γ ≤ Γ, ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ (m' : ℤ) (y : Fin d → ℤ) (Δ : ℕ), 4 ≤ Δ →
        ∀ k : ℤ, 25 * (Δ : ℤ) ≤ k →
      2 * Cα * Real.sqrt γ ≤ 1 / (12 * (Δ : ℝ)) → ∀ (K : ℤ), m' + 1 ≤ K →
      ∀ good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d),
      let U := cube (latticePt m' y) m'
      let Ω₀ := lowInteriorRegion U (m' - lowS k)
      let V := lowBadRegion (m' - k) Ω₀ (lowBadCellEvent (m' - k) Δ (lowT Δ k) good)
      M.P.toMeasure {ω | (1 / 3) ^ lowT Δ k * volume U < volume (V ω)} ≤ 3 * (1 / 3) ^ lowT Δ k →
      ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤
        ENNReal.ofReal (C₁ * Real.exp (-(lowC0 Δ * k))) ∧
        ∀ ω ∈ G, ∀ (u : H1Function (cube (latticePt m' y) (m' + 1))) (F : Vec d → Vec d),
          IsDivFormWeakSolutionOn (coeffField M.nu K ω) (cube (latticePt m' y) (m' + 1)) u F →
          holderHalfSeminorm (cube (latticePt m' y) (m' + 1)) F < ⊤ →
          (∫ x in U \ Ω₀, M.nu * vecNormSq (u.grad x)) + (∫ x in V ω, M.nu * vecNormSq (u.grad x)) ≤
            C₁ * ((∫ x in cube (latticePt m' y) (m' + 1), M.nu * vecNormSq (u.grad x)) +
              (3 : ℝ) ^ (((d : ℝ) + 1) * ((m' + 1 : ℤ) : ℝ)) * (sigmaBar M (m' + 1))⁻¹ *
                (holderHalfSeminorm (cube (latticePt m' y) (m' + 1)) F).toReal ^ 2) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) := by
  obtain ⟨C, Cα, γ₁, hC, hCα, hγ₁, -, H⟩ := foEnergy_small_cube d cstar hc
  obtain ⟨C₄, γ₂, hC₄, hγ₂, H₄⟩ := qilowC_full_cube_tail d hc
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨Cα, max (C₄ + C * Real.exp (2 * C) + 3) (2 * d * (3 * C)), min γ₁ γ₂, hCα,
    le_max_of_le_left ?_,
    lt_min hγ₁ hγ₂, ?_⟩
  · linarith only [hC₄, show 0 ≤ C * Real.exp (2 * C) by positivity]
  intro γ hγ M hM hR m' y Δ hΔ k hk hα K hK good U Ω₀ V hV
  obtain ⟨X, -, hX, hae⟩ := H γ (hγ.trans (min_le_left ..)) M hM (latticePt m' y) (m' + 1)
  have hG := qilowC_event_of_cell_tests M K k (m' - k) good Δ hΔ hk (C₄ := C₄)
    (by linarith only [hC₄])
    (zero_le_one.trans hC) _ X (ae_iff.1 hae) (fun j ↦ (hX j).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hC)
        (Real.one_le_exp (by positivity)))
        (Real.exp_nonneg _))))
    (by simpa only [Set.compl_ofPred, not_le] using
      H₄ γ M hM hR (hγ.trans (min_le_right ..)) K k (by omega)) hV
  refine ⟨_,
    hG.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _))),
    fun ω hω u F hu hF ↦ ?_⟩
  obtain ⟨⟨⟨-, hXω⟩, hvol⟩, hreg⟩ := hω
  have hsmall := hreg K hK u F hu hF
  set D := (∫ x in cube (latticePt m' y) (m' + 1), M.nu * vecNormSq (u.grad x)) +
    (3 : ℝ) ^ (((d : ℝ) + 1) * ((m' + 1 : ℤ) : ℝ)) * (sigmaBar M (m' + 1))⁻¹ *
      (holderHalfSeminorm (cube (latticePt m' y) (m' + 1)) F).toReal ^ 2
  have hf₀ (x : Vec d) : 0 ≤ M.nu * vecNormSq (u.grad x) :=
    mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hσ : 0 < sigmaBar M (m' + 1) := (Annealed.sigmaBar M _).2
  have hD : 0 ≤ D := add_nonneg (integral_nonneg hf₀) (by positivity)
  set a := 2 * Cα * Real.sqrt γ
  have ha : a ≤ 1 := hα.trans ((div_le_one (by positivity)).2 (by
    have : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith only [this]))
  have hvU : volume.real U = ((3 : ℝ) ^ m') ^ d := TwoLevel.chain_volume_cube _ _
  have hs0 : 0 ≤ lowS k := by unfold lowS; omega
  have hE := discarded_integral_le ω hΔ hk y hf₀ (lowBadCellEvent (m' - k) Δ (lowT Δ k) good)
    (E := 3 * C * D / ((3 : ℝ) ^ m') ^ d) (by positivity) hα (fun x hx j hj ↦ ?_) hvol
  · refine hE.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [show volume.real (cube (latticePt m' y) m') = ((3 : ℝ) ^ m') ^ d from hvU,
      mul_assoc (2 * (d : ℝ)),
      div_mul_cancel₀ _ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right ..) hD)
    ring
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (hs0.trans hj)
    have hXi : X ω ≤ i + 1 := by
      have : (X ω : ℤ) ≤ lowS k := hXω
      omega
    obtain ⟨hint, hle⟩ := hsmall x (by rwa [add_sub_cancel_right]) (i + 1) hXi
    rw [show m' + 1 - ((i + 1 : ℕ) : ℤ) = m' - j by push_cast; omega] at hint hle
    refine ⟨hint, hle.trans ?_⟩
    have hvx : volume.real (cube x (m' - j)) = ((3 : ℝ) ^ m') ^ d * (3 : ℝ) ^ (-((d : ℝ) * j)) := by
      rw [show volume.real (cube x (m' - j)) = ((3 : ℝ) ^ (m' - j)) ^ d from
        TwoLevel.chain_volume_cube _ _,
        ← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_intCast 3 m',
        ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
      push_cast
      ring_nf
    have hpow : (3 : ℝ) ^ ((a - d) * ((i + 1 : ℕ) : ℝ)) ≤
        3 * ((3 : ℝ) ^ (a * (j : ℝ)) * (3 : ℝ) ^ (-((d : ℝ) * j))) := by
      nth_rewrite 2 [← Real.rpow_one 3]
      rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [hi]
      push_cast
      linarith only [ha, hd]
    rw [hvx]
    calc _ ≤ C * (3 * ((3 : ℝ) ^ (a * (j : ℝ)) * (3 : ℝ) ^ (-((d : ℝ) * j)))) * D := by gcongr
      _ = _ := by field_simp

/-- **The event of Lemma 13.5(a).** The constants of the cell tests come first; then, for the depth
`b` and the top tolerance `ε₂`, the spacing `Δ`, the depth `k₀` and the threshold `Γ`. The bound on
the discarded energy holds for all solutions on `3^{m'} y + □_{m'+1}` and all loads. -/
theorem exists_loaded_good_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ ε₀ δcnt CX C₆ cw cflat Cδ K2 : ℝ, 1 ≤ CX ∧ IsRegularityTriple d cstar ε₀ δcnt CX ∧
      10 ≤ C₆ ∧ 0 < cw ∧
      0 < cflat ∧ 1 ≤ Cδ ∧ 1 ≤ K2 ∧
    ∀ (b : ℕ) (ε₂ : ℝ), ε₂ ∈ Set.Ioc 0 (1 / 2) →
    ∃ (Δ k₀ : ℕ) (C₁ Γ : ℝ), 4 ≤ Δ ∧ 25 * Δ ≤ k₀ ∧ 2 * b + 20 ≤ k₀ ∧ 1 ≤ C₁ ∧ 0 < Γ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ Γ → let h := blockLength κ γ
    5 ≤ h ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) →
    let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (h : ℝ) →
    ∀ (m' : ℤ) (y : Fin d → ℤ) (k : ℤ), (k₀ : ℤ) ≤ k → k ≤ m' - n - kin → ∀ K : ℤ, m' + 1 ≤ K →
    let U := cube (latticePt m' y) m'
    let Ω₀ := lowInteriorRegion U (m' - lowS k)
    let good (l : ℤ) (z : Fin d → ℤ) :=
      {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b K l hnl z}
    let V := lowBadRegion (m' - k) Ω₀ (lowBadCellEvent (m' - k) Δ (lowT Δ k) good)
    ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤
      ENNReal.ofReal (C₁ * Real.exp (-(lowC0 Δ * k))) ∧
      ∀ ω ∈ G, ∀ (u : H1Function (cube (latticePt m' y) (m' + 1))) (F : Vec d → Vec d),
        IsDivFormWeakSolutionOn (coeffField M.nu K ω) (cube (latticePt m' y) (m' + 1)) u F →
        holderHalfSeminorm (cube (latticePt m' y) (m' + 1)) F < ⊤ →
        (∫ x in U \ Ω₀, M.nu * vecNormSq (u.grad x)) + (∫ x in V ω, M.nu * vecNormSq (u.grad x)) ≤
          C₁ * ((∫ x in cube (latticePt m' y) (m' + 1), M.nu * vecNormSq (u.grad x)) +
            (3 : ℝ) ^ (((d : ℝ) + 1) * ((m' + 1 : ℤ) : ℝ)) * (sigmaBar M (m' + 1))⁻¹ *
              (holderHalfSeminorm (cube (latticePt m' y) (m' + 1)) F).toReal ^ 2) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) := by
  obtain ⟨ε₀, δcnt, CX, hε₀, hδ, hCX, htriple⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨Cα, C₁, γ₁, hCα, hC₁, hγ₁, Hen⟩ := exists_energy_event d hcstar.1
  obtain ⟨C₆, cw, cflat, Cδ, K2, C₃, D, Ccnt, J, hC₆, hcw, -, hcf, -, hCδ, hK2, hC₃, hD,
    hCcnt, Hbad⟩ :=
    qilowB_bad_cell d hd hcstar hκ ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  refine ⟨ε₀, δcnt, CX, C₆, cw, cflat, Cδ, K2, hCX, htriple, hC₆, hcw, hcf, hCδ, hK2,
    fun b ε₂ hε₂ ↦ ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨Ctop, hCtop, Hbad⟩ := Hbad ε₂ hε₂
  obtain ⟨γ₂, hγ₂, Hbad⟩ := Hbad 1 zero_le_one
  -- the spacing
  obtain ⟨jd, hjd⟩ : ∃ jd : ℕ, 1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 := by
    obtain ⟨jd, h⟩ := pow_unbounded_of_one_lt (2 * (1 + Real.sqrt d)) (by norm_num : (1 : ℝ) < 3)
    exact ⟨jd, by rw [zpow_natCast]; linarith only [h]⟩
  obtain ⟨Δ, hΔ₁, hΔ₂, -, hrep⟩ := qilowC_choose_spacing (Creg := 0)
    (C := Real.sqrt d * K2 * (D * C₃ ^ 4))
    (q := cw / 4) le_rfl (by positivity) (by positivity) (b + jd + J) jd
  have hΔ0 : 0 < Δ := by omega
  -- the disorder
  obtain ⟨Γ, hΓ, hΓle, HΓ⟩ := qilowC_choose_disorder (κ := κ) (cflat := cflat) (Γ := min γ₁ γ₂)
    (Cα := Cα) (Ct := Ctop)
    (Cb := Ccnt) (δcnt := δcnt) (CX := CX) (P := (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d) (q₁ := 1)
    (q₂ := 1) (H := 5)
    hκ.1 hcf (lt_min hγ₁ hγ₂) (by linarith only [hCα]) (by linarith only [hCtop])
      (by linarith only [hCcnt]) hδ.1
    (by linarith only [hCX]) (by positivity) one_pos one_pos hΔ0
  refine ⟨Δ, max (25 * Δ) (2 * b + 20), C₁, Γ, by omega, le_max_left .., le_max_right ..,
    hC₁, hΓ, ?_⟩
  intro γ hγ hγΓ h
  obtain ⟨-, hh5, -, hα, htop, hcnt, hexp, -, -⟩ := HΓ γ hγ hγΓ
  have hγ' := le_min_iff.1 (hγΓ.trans hΓle)
  have hh5' : 5 ≤ h := by exact_mod_cast hh5
  refine ⟨hh5', ?_⟩
  intro M hM hR e' he p hp hpc kin n hn m' y k hk hkmax K hK U Ω₀ good V
  have hk1 : 25 * (Δ : ℤ) ≤ k := by omega
  have hk2 : 2 * (b : ℤ) + 20 ≤ k := by omega
  have hs : 0 ≤ lowS k ∧ lowS k ≤ k := by unfold lowS; omega
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells (L := m' - k) (s := m' - lowS k) (m' := m')
    (by omega) (by omega) y
  have hscale : lowScale (m' - k) 0 Δ (lowT Δ k) + 2 ≤ K := by
    have := lowScale_top_le hΔ0 (m' := m') hk2
    unfold lowScale at this ⊢
    omega
  refine Hen γ hγ'.1 M hM hR m' y Δ (by omega) k hk1
    ((le_div_iff₀ (by positivity)).2 (by linarith only [hα])) K hK good
    ((Hbad γ M hM hR hM.2.2 hγ hγ'.2 p hp hpc n hn e' he δcnt CX ⟨hcnt,
      hδ.2⟩ (by linarith only [hCX]) hexp b Δ jd
      (lowT Δ k) (by omega) hΔ₂ (by omega) hjd htop (by simpa only [mul_assoc] using hrep)
        hh5' (m' - k) K
      (by change n + kin ≤ _; omega) hscale).2 hfin hbase
      (volume_cube_pos (latticePt m' y) m').ne' (volume_cube_lt_top (latticePt m' y) m').ne)

end ScalarMultifractal.Forced
