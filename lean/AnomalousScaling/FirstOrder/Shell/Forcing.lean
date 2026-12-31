module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-!
# The forcing of one shell on a cube (`l.fo.shell`(a))

AZ Lemma `l.fo.shell`(a) (`sections/13-first-order.tex:66-72` and `:85-102`): for a cube
`V = x_V + □_{m_V}`, `k ≤ m_V`, `φ ∈ H¹(V)`, the partition forcing `G = 𝔊^V_k(φ)` of a shell `j`
and a cube `U ⊆ V`, `σ⁻¹‖G‖_{L̲²(U)} ≤ C σ⁻¹ 𝔰_k(U^{[k]}) B^0_φ(U)`, and `G` has amplitude
`C σ⁻¹ 𝔰_k(U^{[k]}) B_φ(U)` at the shell `k` on `U`.

The shell `j` is arbitrary, so the statement covers `𝔊'` and `𝔰'` of a copy of the shell.
`𝔰_k(S)` is `AnomalousScaling.Root.shellSize 0 k S j`; it is finite on bounded sets, and `B^0`, `B` are finite
for `φ ∈ H¹(V)`, so the values `toReal` below are the quantities of the text.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.TwoLevel (partitionForcing partitionShell)
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (normalizedL2On_congr_ae)
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `‖|g|‖_{L̲²(U)}` depends on `g` only up to a null set of `U`. -/
private theorem foShell_vecNorm_congr {U : Set (Vec d)} {g g' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] g') :
    (normalizedL2On U fun p ↦ vecNorm (g p)) = normalizedL2On U fun p ↦ vecNorm (g' p) :=
  normalizedL2On_congr_ae (h.fun_comp vecNorm)

/-- The cubes of a cell `Q ⊆ U` of scale `k` are among those of `U`, when `U` has scale
`t ≥ k`. -/
private theorem foShell_foCubes_cell {xV y w : Vec d} {mV k t : ℤ} (h : cube w k ⊆ cube y t)
    {q : Vec d × ℤ} (hq : q ∈ foCubes xV mV k w k) : q ∈ foCubes xV mV k y t := by
  rcases hq with ⟨h1, h2, p, hp, a, ha, e, he, rfl⟩ | h'
  · exact Or.inl ⟨h1, h2, _, hp, a, h ha, e, he, rfl⟩
  · exact absurd h'.1 (lt_irrefl _)

/-- A measurable representative `ψ` of `φ` and a measurable field `G` equal to `𝔊^V_k(φ)` and
to `𝔊^V_k(ψ)` almost everywhere on the parts of `V`. -/
private theorem foShell_representative (j : ShellField d) (k : ℤ) {xV : Vec d} {mV : ℤ}
    {φ : Vec d → ℝ} (hφ : MemLp φ 2 (volume.restrict (cube xV mV))) :
    ∃ (ψ : Vec d → ℝ) (G : Vec d → Vec d), Measurable ψ ∧
      MemLp ψ 2 (volume.restrict (cube xV mV)) ∧ φ =ᵐ[volume.restrict (cube xV mV)] ψ ∧
      Measurable G ∧ ∀ W ⊆ cube xV mV,
        partitionForcing j k xV mV φ =ᵐ[volume.restrict W] G ∧
          partitionForcing j k xV mV ψ =ᵐ[volume.restrict W] G := by
  have hm := hφ.aestronglyMeasurable.aemeasurable
  obtain ⟨ψ, hψm, hψae⟩ : ∃ ψ : Vec d → ℝ, Measurable ψ ∧
      φ =ᵐ[volume.restrict (cube xV mV)] ψ := ⟨_, hm.measurable_mk, hm.ae_eq_mk⟩
  obtain ⟨Y, hY⟩ := AnomalousScaling.TwoLevel.chain_exists_index k (AnomalousScaling.TwoLevel.isBox_cube xV mV).isBounded
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Vec d, G = fun p ↦ ∑ i ∈ Y,
      (ψ p - volumeAverage (cube (latticePt k i) (k + 1) ∩ cube xV mV) ψ) •
        partitionShell j k i p := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    exact Finset.measurable_fun_sum _ fun i _ ↦ (hψm.sub_const _).smul
      (AnomalousScaling.TwoLevel.chain_contDiff_partitionShell j k i).continuous.measurable
  have hGψ : partitionForcing j k xV mV ψ =ᵐ[volume.restrict (cube xV mV)] G :=
    (ae_restrict_mem (compare_cube_domain xV mV).1.isOpen.measurableSet).mono fun p hp ↦ by
      rw [hG]
      exact AnomalousScaling.TwoLevel.chain_tsum_eq_sum j (fun i h ↦ (hY i).2 h) hp _
  have hGφ := (AnomalousScaling.TwoLevel.chain_forcing_congr j k hψae).trans hGψ
  exact ⟨ψ, G, hψm, hφ.ae_eq hψae, hψae, hGm, fun W hW ↦
    ⟨ae_restrict_of_ae_restrict_of_subset hW hGφ,
      ae_restrict_of_ae_restrict_of_subset hW hGψ⟩⟩

/-- The amplitude on a cube `U` of scale `t ≥ k` from local bounds `β_z` of the oscillations
around its cells `Q̃_k(U)`. -/
theorem foShell_amplitude_of_local (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s)
    (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ), 0 < σ → ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV →
      ∀ φ : Vec d → ℝ, MemLp φ 2 (volume.restrict (cube xV mV)) →
      ∀ (j : ShellField d) (y : Vec d) (t : ℤ), cube y t ⊆ cube xV mV → k ≤ t →
      ∀ S : ℝ, 0 ≤ S → (∀ p ∈ cube y t, Root.shellWeight k j p ≤ S) →
      ∀ β : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ β z) →
      (∀ z ∈ foCentres d k t, ∀ q ∈ foCubes xV mV k (y + latticePt (k - 1) z) k,
        foOsc s q.1 q.2 φ ≤ ENNReal.ofReal (β z)) →
      ∀ B : ℝ, 0 ≤ B → (∑ᶠ z ∈ foCentres d k t, β z ^ 2) / (foCentres d k t).ncard ≤ B ^ 2 →
        HasFoAmplitude σ s (C * σ⁻¹ * S * B) y t k (partitionForcing j k xV mV φ) := by
  obtain ⟨Cs, hCs, hsmall⟩ := foShell_small_cube d hs.le hs2
  obtain ⟨Ca, hCa, hamp⟩ := foShell_amplitude_of_cells d hs
  refine ⟨Ca * (2 * Cs), by positivity,
    fun σ hσ xV mV k hk φ hφ j y t hyV hkt S hS0 hS β hβ0 hβ B hB0 hmean ↦ ?_⟩
  obtain ⟨ψ, G, hψm, hψ, hψae, hGm, hrep⟩ := foShell_representative j k hφ
  have hGL : MemVectorL2 (cube y t) G :=
    (AnomalousScaling.TwoLevel.chain_memVectorL2_forcing j k
      (compare_cube_domain y t).1.isOpen.measurableSet hyV hψ).ae_eq (hrep _ hyV).2
  have hsub : ∀ z ∈ foCentres d k t, cube (y + latticePt (k - 1) z) k ⊆ cube y t :=
    fun z hz ↦ foCentres_cube_subset hz y
  have hcell : ∀ z ∈ foCentres d k t,
      fracSeminorm s (cube (y + latticePt (k - 1) z) k) G ≠ ∞ ∧
        foCellSize σ s (y + latticePt (k - 1) z) k G ≤ 2 * Cs * σ⁻¹ * S * β z := by
    intro z hz
    set w := y + latticePt (k - 1) z with hw
    have hwV : cube w k ⊆ cube xV mV := (hsub z hz).trans hyV
    have hosc : ∀ q ∈ foCubes xV mV k w k, foOsc s q.1 q.2 ψ ≤ ENNReal.ofReal (β z) :=
      fun q hq ↦ by
        rw [← (foShell_foOsc_congr s (ae_restrict_of_ae_restrict_of_subset
          (foCubes_subset hq) hψae)).2]
        exact hβ z hz q hq
    have h := hsmall xV mV k hk ψ hψm hψ j w k le_rfl hwV S hS0
      (fun p hp ↦ hS p (hsub z hz hp)) (β z) (hβ0 z)
    have h1 := h.1 fun q hq ↦
      (ENNReal.ofReal_le_ofReal_iff (hβ0 z)).1 (le_self_add.trans (hosc q hq))
    have h2 := h.2 hosc
    have hGw := (hrep _ hwV).2
    rw [foShell_vecNorm_congr hGw] at h1
    rw [foShell_fracSeminorm_congr s hGw] at h2
    have hCSβ : 0 ≤ Cs * S * β z := mul_nonneg (mul_nonneg hCs.le hS0) (hβ0 z)
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2, ?_⟩
    have h3 := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hCSβ (Real.rpow_nonneg zero_le_three _)) h2
    have h4 : (3 : ℝ) ^ (s * k) * (fracSeminorm s (cube w k) G).toReal ≤ Cs * S * β z := by
      refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_three _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [foCellSize]
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h4) (inv_nonneg.2 hσ.le)).trans_eq ?_
    ring
  have hM : 0 ≤ 2 * Cs * σ⁻¹ * S :=
    mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hσ.le)) hS0
  have h := hamp σ hσ y t k hkt G hGm hGL (fun z hz ↦ (hcell z hz).1)
    (2 * Cs * σ⁻¹ * S * B) (mul_nonneg hM hB0) (by
      have hfin := finite_foCentres (d := d) hkt
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hmean ⊢
      have hsum : ∑ z ∈ hfin.toFinset, foCellSize σ s (y + latticePt (k - 1) z) k G ^ 2 ≤
          (2 * Cs * σ⁻¹ * S) ^ 2 * ∑ z ∈ hfin.toFinset, β z ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz ↦ ?_
        rw [← mul_pow]
        refine pow_le_pow_left₀ ?_ (hcell z (hfin.mem_toFinset.1 hz)).2 2
        exact mul_nonneg (inv_nonneg.2 hσ.le) (add_nonneg (normalizedL2On_nonneg _ _)
          (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
      refine (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans ?_
      rw [mul_div_assoc, mul_pow (2 * Cs * σ⁻¹ * S)]
      exact mul_le_mul_of_nonneg_left hmean (sq_nonneg _))
  have e : Ca * (2 * Cs * σ⁻¹ * S * B) = Ca * (2 * Cs) * σ⁻¹ * S * B := by ring
  rw [e] at h
  obtain ⟨-, h2, h3, h4⟩ := h
  have hU := (hrep _ hyV).1
  refine ⟨hGL.ae_eq hU.symm, ?_, ?_, fun hk' ↦ ?_⟩
  · rwa [foShell_fracSeminorm_congr s hU]
  · rw [foForcing, foShell_vecNorm_congr hU, foShell_fracSeminorm_congr s hU]
    exact h3
  · refine le_trans (le_of_eq (congrArg (fun a ↦ Real.sqrt (a / _))
      (finsum_mem_congr rfl fun z hz ↦ ?_))) (h4 hk')
    have hz' := (hrep _ ((hsub z hz).trans hyV)).1
    rw [foCellSize, foCellSize, foShell_vecNorm_congr hz', foShell_fracSeminorm_congr s hz']

/-- **`l.fo.shell`(a)** (`13:71`, `13:85-102`): on a cube `U = y + □_t` of `V`,
`σ⁻¹‖𝔊^V_k(φ)‖_{L̲²(U)} ≤ C σ⁻¹ 𝔰_k(U^{[k]}) B^0_φ(U)`, and `𝔊^V_k(φ)` has amplitude
`C σ⁻¹ 𝔰_k(U^{[k]}) B_φ(U)` at the shell `k` on `U`. -/
theorem fo_shell_forcing_cube (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ (φ : H1Function (cube xV mV))
      (j : ShellField d) (σ : ℝ), 0 < σ → ∀ (y : Vec d) (t : ℤ), cube y t ⊆ cube xV mV →
        σ⁻¹ * normalizedL2On (cube y t)
              (fun p ↦ vecNorm (partitionForcing j k xV mV φ.toFun p)) ≤
            C * σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube y t)) j).toReal *
              (foB0 xV mV k y t φ.toFun).toReal ∧
          HasFoAmplitude σ s
            (C * σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube y t)) j).toReal *
              (foB s xV mV k y t φ.toFun).toReal)
            y t k (partitionForcing j k xV mV φ.toFun) := by
  obtain ⟨Cs, hCs, hsmall⟩ := foShell_small_cube d hs.le hs2
  obtain ⟨Ca, hCa, hloc⟩ := foShell_amplitude_of_local d hs hs2
  set R : ℝ := Real.sqrt (3 ^ d) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨Ca + 2 * Cs + R * Cs, by positivity, fun xV mV k hk φ j σ hσ y t hyV ↦ ?_⟩
  set S := (Root.shellSize 0 k (foNbhd k (cube y t)) j).toReal with hSdef
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : ∀ p ∈ cube y t, Root.shellWeight k j p ≤ S :=
    (AnomalousScaling.TwoLevel.chain_shellSize_enlarged k j (AnomalousScaling.TwoLevel.isBox_cube y t).isBounded).2
  have hBfin : foB s xV mV k y t φ.toFun ≠ ∞ := foB_ne_top hs hs2 xV mV k y t φ
  have hB0le := foB0_le_foB s xV mV k y t φ.toFun
  have hB0fin : foB0 xV mV k y t φ.toFun ≠ ∞ := ne_top_of_le_ne_top hBfin hB0le
  set b := (foB s xV mV k y t φ.toFun).toReal with hbdef
  set b0 := (foB0 xV mV k y t φ.toFun).toReal with hb0def
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hb00 : 0 ≤ b0 := ENNReal.toReal_nonneg
  have hbb : b0 ≤ b := ENNReal.toReal_mono hBfin hB0le
  have hosc : ∀ q ∈ foCubes xV mV k y t, foOsc s q.1 q.2 φ.toFun ≤ ENNReal.ofReal b :=
    fun q hq ↦ by
      rw [hbdef, ENNReal.ofReal_toReal hBfin]
      exact le_iSup₂ (f := fun q (_ : q ∈ foCubes xV mV k y t) ↦ foOsc s q.1 q.2 φ.toFun) q hq
  have hM : ∀ q ∈ foCubes xV mV k y t,
      cubeOscillation (cube q.1 q.2) q.2 φ.toFun ≤ b0 := fun q hq ↦ by
    refine (ENNReal.ofReal_le_ofReal_iff hb00).1 ?_
    rw [hb0def, ENNReal.ofReal_toReal hB0fin]
    exact le_iSup₂ (f := fun q (_ : q ∈ foCubes xV mV k y t) ↦
      ENNReal.ofReal (cubeOscillation (cube q.1 q.2) q.2 φ.toFun)) q hq
  obtain ⟨ψ, G, hψm, hψ, hψae, hGm, hrep⟩ := foShell_representative j k φ.memL2
  have hcongr : ∀ W ⊆ cube xV mV, partitionForcing j k xV mV φ.toFun
      =ᵐ[volume.restrict W] partitionForcing j k xV mV ψ := fun W hW ↦
    (hrep W hW).1.trans (hrep W hW).2.symm
  have hMψ : ∀ q ∈ foCubes xV mV k y t, cubeOscillation (cube q.1 q.2) q.2 ψ ≤ b0 :=
    fun q hq ↦ by
      rw [← (foShell_foOsc_congr s (ae_restrict_of_ae_restrict_of_subset
        (foCubes_subset hq) hψae)).1]
      exact hM q hq
  have hGL : MemVectorL2 (cube y t) (partitionForcing j k xV mV φ.toFun) :=
    AnomalousScaling.TwoLevel.chain_memVectorL2_forcing j k
      (compare_cube_domain y t).1.isOpen.measurableSet hyV φ.memL2
  have hσ' : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ.le
  have hCle : ∀ {c : ℝ}, c ≤ Ca + 2 * Cs + R * Cs → ∀ {a : ℝ}, 0 ≤ a →
      c * σ⁻¹ * S * a ≤ (Ca + 2 * Cs + R * Cs) * σ⁻¹ * S * a := fun hc _ ha ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hσ') hS0) ha
  have hRCs : 0 ≤ R * Cs := mul_nonneg hR0 hCs.le
  have hnormle : ∀ c : ℝ, c ≤ Ca + 2 * Cs + R * Cs →
      normalizedL2On (cube y t)
          (fun p ↦ vecNorm (partitionForcing j k xV mV φ.toFun p)) ≤ c * S * b0 →
      σ⁻¹ * normalizedL2On (cube y t)
          (fun p ↦ vecNorm (partitionForcing j k xV mV φ.toFun p)) ≤
        (Ca + 2 * Cs + R * Cs) * σ⁻¹ * S * b0 := fun c hc h ↦ by
    refine (mul_le_mul_of_nonneg_left h hσ').trans (le_trans (le_of_eq ?_) (hCle hc hb00))
    ring
  rcases lt_or_ge t k with htk | hkt
  · have h := hsmall xV mV k hk ψ hψm hψ j y t htk.le hyV S hS0 hS
    have h1 : normalizedL2On (cube y t)
        (fun p ↦ vecNorm (partitionForcing j k xV mV φ.toFun p)) ≤ Cs * S * b0 := by
      rw [foShell_vecNorm_congr (hcongr _ hyV)]
      exact (h b0 hb00).1 hMψ
    have h2 : fracSeminorm s (cube y t) (partitionForcing j k xV mV φ.toFun) ≤
        ENNReal.ofReal (Cs * S * b * (3 : ℝ) ^ (-(s * t))) := by
      rw [foShell_fracSeminorm_congr s (hcongr _ hyV)]
      refine (h b hb0).2 fun q hq ↦ ?_
      rw [← (foShell_foOsc_congr s (ae_restrict_of_ae_restrict_of_subset
        (foCubes_subset hq) hψae)).2]
      exact hosc q hq
    refine ⟨hnormle Cs (by linarith only [hCa, hCs, hRCs]) h1,
      hGL, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2, ?_,
      fun hk' ↦ absurd hk' (not_le.2 htk)⟩
    have h3 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg
      (mul_nonneg hCs.le hS0) hb0) (Real.rpow_nonneg zero_le_three _)) h2
    have hmax : max ((t : ℝ) - k) 0 = 0 :=
      max_eq_right (sub_nonpos.2 (by exact_mod_cast htk.le))
    have h4 : (3 : ℝ) ^ (s * t) *
        (fracSeminorm s (cube y t) (partitionForcing j k xV mV φ.toFun)).toReal ≤
          Cs * S * b := by
      refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_three _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hmax, mul_zero, neg_zero, Real.rpow_zero, one_mul, foForcing, ← mul_add]
    have h5 : normalizedL2On (cube y t)
        (fun p ↦ vecNorm (partitionForcing j k xV mV φ.toFun p)) ≤ Cs * S * b :=
      h1.trans (mul_le_mul_of_nonneg_left hbb (mul_nonneg hCs.le hS0))
    refine (mul_le_mul_of_nonneg_left (add_le_add h5 h4) hσ').trans
      (le_trans (le_of_eq ?_) (hCle (c := 2 * Cs) (by linarith only [hCa, hRCs]) hb0))
    ring
  · constructor
    · -- the norm, from the cells
      refine hnormle (R * Cs) (by linarith only [hCa, hCs]) ?_
      rw [foShell_vecNorm_congr (hrep _ hyV).1, mul_assoc R Cs, mul_assoc R]
      refine foShell_foNorm_le_of_cells hkt hGm (hGL.ae_eq (hrep _ hyV).1)
        (mul_nonneg (mul_nonneg hCs.le hS0) hb00) ?_
      rw [Set.ncard_eq_toFinset_card _ (finite_foCentres hkt), ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun z hz ↦
        pow_le_pow_left₀ (normalizedL2On_nonneg _ _) ?_ 2
      have hz' := (finite_foCentres (d := d) hkt).mem_toFinset.1 hz
      have hwU := foCentres_cube_subset hz' y
      rw [← foShell_vecNorm_congr (hrep _ (hwU.trans hyV)).1,
        foShell_vecNorm_congr (hcongr _ (hwU.trans hyV))]
      refine (hsmall xV mV k hk ψ hψm hψ j _ k le_rfl (hwU.trans hyV) S hS0
        (fun p hp ↦ hS p (hwU hp)) b0 hb00).1 fun q hq ↦ hMψ q ?_
      exact foShell_foCubes_cell hwU hq
    · have h := hloc σ hσ xV mV k hk φ.toFun φ.memL2 j y t hyV hkt S hS0 hS (fun _ ↦ b)
        (fun _ ↦ hb0) (fun z hz q hq ↦ hosc q
          (foShell_foCubes_cell (foCentres_cube_subset hz y) hq)) b hb0 (by
          have hfin := finite_foCentres (d := d) hkt
          rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul,
            Set.ncard_eq_toFinset_card _ hfin]
          exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) (le_of_eq (mul_comm _ _)))
      have hle := hCle (c := Ca) (by linarith only [hCs, hRCs]) hb0
      exact ⟨h.1, h.2.1, h.2.2.1.trans hle, fun hk' ↦ (h.2.2.2 hk').trans hle⟩

end AnomalousScaling.FirstOrder
