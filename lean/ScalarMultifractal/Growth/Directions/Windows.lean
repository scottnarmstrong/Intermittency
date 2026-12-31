module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Frozen.Defs.residueScale
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Oscillation.Fatou
import IntermittentField.Exponents.Oscillation.Fixed
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.Window.Maximal
import ScalarMultifractal.Growth.Directions.Residue

/-!
# Entries of the inviscid cell matrices near a compact set, at large depth

The cells of scale `-(t + k + 5)` which meet a ball `{|x|_∞ ≤ N 3^{-(k+5)}}` inside the unit
cube are covered by finitely many windows of the fixed scale `-(k+3)`. The maximal bound on a window
at positive viscosity needs only that the structure function is monotone up to a constant over finitely
many scales, which holds at small viscosity; the bound passes to zero viscosity by Fatou's lemma.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Growth

/-- For small `γ` every order in `[1, P]` lies in the pressure range, and the block length is
positive. -/
private theorem exists_mem_pressureRange {P c γ1 : ℝ} (hP : 1 ≤ P) (hc : 0 < c) (h1 : 0 < γ1) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → 0 < blockLength (5 / 6) γ ∧
      ∀ s : ℝ, 1 ≤ s → s ≤ P → (γ, s) ∈ pressureRange (5 / 6) c γ1 := by
  have hP0 : 0 < P := by linarith
  have hcP : 0 < c / P := div_pos hc hP0
  obtain ⟨γ2, h2, -, Hh⟩ := exconv_blockLength_threshold (κ := 5 / 6) (by norm_num) 1
    (c := (c / P) ^ 2) (pow_pos hcP 2)
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hh1, hh2⟩ := Hh γ hγ (hle.trans (min_le_right _ _))
  refine ⟨by exact_mod_cast lt_of_lt_of_le one_pos hh1, fun s hs hsP ↦
    ⟨hγ, hle.trans (min_le_left _ _), hs, hsP.trans ?_⟩⟩
  have hx : 0 < γ * (blockLength (5 / 6) γ : ℝ) := mul_pos hγ (by linarith)
  have h := Real.rpow_le_rpow_of_nonpos hx hh2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have h' : ((c / P) ^ 2) ^ (-(1 / 2 : ℝ)) = P / c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcP.le]
    norm_num
    rw [Real.rpow_neg_one, inv_div]
  rw [h'] at h
  calc P = c * (P / c) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le

/-- The window scale `-(k+3)` above the cell scale `-(t + k + 5)`, written with a residue and a
number of blocks. -/
private theorem exists_eq_residueScale {h : ℤ} (hh : 0 < h) (t k : ℕ) :
    ∃ (r : Fin h.toNat) (b : ℕ),
      -((k : ℤ) + 3) = residueScale (-((t : ℤ) + (k + 5))) h r b := by
  have h1 := Int.emod_lt_of_pos (t : ℤ) hh
  have h2 := Int.emod_nonneg (t : ℤ) hh.ne'
  refine ⟨⟨((t : ℤ) % h).toNat, by omega⟩, ((t : ℤ) / h).toNat, ?_⟩
  have hb : ((((t : ℤ) / h).toNat : ℕ) : ℤ) = (t : ℤ) / h :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity) hh.le)
  have hr : ((((t : ℤ) % h).toNat : ℕ) : ℤ) = (t : ℤ) % h := Int.toNat_of_nonneg h2
  have := Int.emod_add_mul_ediv (t : ℤ) h
  simp only [residueScale]
  rw [hb, hr, mul_comm ((t : ℤ) / h) h]
  linarith

/-- The bound for the cells near a compact set at all sufficiently small positive viscosities. -/
private theorem exists_eventually_window_sum_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ k N : ℕ, 2 * N + 9 ≤ 3 ^ (k + 5) →
      ∀ W : Set (Vec d), W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (k + 5)) →
      ∀ e ξ : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm ξ = 1 → ∀ t : ℕ,
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
            (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty},
          (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) * |vecDot e (matVecMul (cubeMatrix ν.2 0 0
            (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5)))) ω) ξ)| ^ s)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal ((2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ s * C ^ s) *
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e s (-((k : ℤ) + 3))
            (-((t : ℤ) + (k + 5))) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, Cδ, -, c, hc, Hw⟩ := qwindow_max_of_growth d hd (cstar := cstar) (κ := 5 / 6)
    ⟨hcstar.1, hcstar.2⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨γ1, h1, Hw⟩ := Hw c ⟨hc.1, le_rfl⟩
  obtain ⟨γ2, h2, H2⟩ := exists_mem_pressureRange hP hc.1 h1.1
  obtain ⟨γ3, h3, Hm⟩ := exists_eventually_almostMonotone d hd cstar hcstar
  refine ⟨min γ2 γ3, C, lt_min h2 h3, hC, ?_⟩
  intro γ hγ hle M hM hrot s hs hsP k N hN W hW e ξ he hξ t
  obtain ⟨hh0, hrange⟩ := H2 γ hγ (hle.trans (min_le_left _ _))
  have hh : 0 < blockLength (5 / 6) M.gamma := by rwa [show M.gamma = γ from hM.1]
  obtain ⟨r, b, hres⟩ := exists_eq_residueScale hh t k
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [Book.Ch02.vecNorm] at he
  filter_upwards [Hm γ hγ (hle.trans (min_le_right _ _)) M hM hrot s hs e he (5 / 6)
    (-((t : ℤ) + (k + 5))) r b] with ν hν
  exact exosc_cells_nu_gen { M with nu := ν.1, nu_pos := ν.2 } Cδ (C ^ s) t k N hN hW he0
    (by linarith) hξ _ fun m _ ↦ Hw (hrange s hs hsP) { M with nu := ν.1, nu_pos := ν.2 } hM hrot
      (-((t : ℤ) + (k + 5))) e he r b hν (exoscWindowAt k m) hres
      (by change -((t : ℤ) + (k + 5)) + 2 ≤ -((k : ℤ) + 3); omega) 0
      (by change -((k : ℤ) + 3) ≤ 0; omega)

/-- Fatou's lemma as the viscosity tends to zero, with a convergent bound on the right side. -/
private theorem lintegral_le_of_tendsto_viscosity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : {v : ℝ // 0 < v} → Ω → ℝ} {g : Ω → ℝ} {S : {v : ℝ // 0 < v} → ℝ≥0∞} {L : ℝ≥0∞} {A : ℝ}
    (hf : ∀ ν, AEMeasurable (f ν) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun ν ↦ f ν ω) (comap Subtype.val (𝓝[>] 0)) (𝓝 (g ω)))
    (hS : Tendsto S (comap Subtype.val (𝓝[>] 0)) (𝓝 L))
    (hle : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∫⁻ ω, ENNReal.ofReal (f ν ω) ∂μ ≤ ENNReal.ofReal A * S ν) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ ≤ ENNReal.ofReal A * L := by
  have := ivlim_neBot
  obtain ⟨ν, hseq⟩ := exists_seq_tendsto (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0))
  exact exosc_fatou (fun j ↦ (hf (ν j)).ennreal_ofReal)
    (hlim.mono fun ω h ↦ (ENNReal.tendsto_ofReal h).comp hseq)
    (ENNReal.Tendsto.const_mul (hS.comp hseq) (Or.inr ENNReal.ofReal_ne_top))
    (hseq.eventually hle)

/-- **Moments of an entry over the cells near a compact set.** For `P ≥ 1` there are `γ0 > 0` and
`C ≥ 1` such that for all `γ ≤ γ0`, every model and every order `1 ≤ s ≤ P`, the weighted sum of the
moments of `e · 𝔹 ξ` over the cells of scale `-(t + k + 5)` meeting `W ⊆ {|x|_∞ ≤ N 3^{-(k+5)}}`,
`2 N + 9 ≤ 3^{k+5}`, is at most a constant depending on `d, k, N, C, P` times the inviscid structure
function of depth `t + 2` in the direction `e`. -/
theorem exists_lintegral_window_sum_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (P : ℝ) (hP : 1 ≤ P) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → s ≤ P → ∀ k N : ℕ, 2 * N + 9 ≤ 3 ^ (k + 5) →
      ∀ W : Set (Vec d), W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (k + 5)) →
      ∀ e ξ : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm ξ = 1 → ∀ t : ℕ,
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
            (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty},
          (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) * |vecDot e (matVecMul (inviscidCellMatrix 0
            (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ω) ξ)| ^ s)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal ((2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ P * C ^ P) *
          inviscidStructureFn M e s ((t : ℤ) + 2) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, C, h1, hC, H1⟩ := exists_eventually_window_sum_le d hd cstar hcstar P hP
  obtain ⟨γ2, h2, HT⟩ := exosc_ae_tendsto_gen d hd cstar hcstar
  obtain ⟨γ3, h3, HL⟩ := exjoin_structure_limit d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), C, lt_min h1 (lt_min h2 h3), hC, ?_⟩
  intro γ hγ hle M hM hrot s hs hsP k N hN W hW e ξ he hξ t
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hle2, hle3⟩ := hle
  have hs0 : 0 < s := by linarith
  have hk : (0 : ℤ) ≤ (t : ℤ) + (k + 5) := by omega
  have hfat := lintegral_le_of_tendsto_viscosity
    (fun ν ↦ exosc_aemeasurable_sum_gen { M with nu := ν.1, nu_pos := ν.2 } hk W e ξ hs0.le
      ((3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ))))
    (HT γ hγ hle2 M hM hrot ((t : ℤ) + (k + 5)) hk W e ξ hs0
      ((3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ))))
    (HL γ hγ hle3 M hM hrot e he s hs0 (-((k : ℤ) + 3)) (-((t : ℤ) + (k + 5))) (by omega))
    (H1 γ hγ hle1 M hM hrot s hs hsP k N hN W hW e ξ he hξ t)
  have hcongr : ∀ (a : ℤ) (h : a = (t : ℤ) + 2) (ha : 2 ≤ a),
      inviscidStructureFn M e s a ha = inviscidStructureFn M e s ((t : ℤ) + 2) (by omega) := by
    rintro a rfl _
    rfl
  rw [hcongr _ (by omega)] at hfat
  refine hfat.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have h31 : (1 : ℝ) ≤ 3 ^ (k + 3) * Real.sqrt d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hd1
  gcongr

end ScalarMultifractal.Growth
