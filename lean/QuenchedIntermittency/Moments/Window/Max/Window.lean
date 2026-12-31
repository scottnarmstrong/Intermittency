module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Exports.RobustMaxRoot
import AnomalousScaling.Frozen.Defs.AlmostMonotone
import AnomalousScaling.Frozen.Defs.residueScale
import IntermittentField.Frozen.structureFn_almost_monotone
import IntermittentField.Frozen.structureFn_eq_structureFunction
import QuenchedIntermittency.Moments.Window.Max.Flat

/-!
# Proposition 5.4(a): the expected maximal observable of one window

`sections/03-moments.tex:69-75, 86-95` (`e.mom.window.max`): for a window `w` of scale `l ≥ n + 2`
and `l̄ ≥ l`, `E[max_{l ≤ l' ≤ l̄} S*_{w,e''}(a_{l'})] ≤ C^p 𝒮_p(l; n)`.

By `qiwinA_flat_le_robustMax` the left side is at most `C₁^p 𝖬_{b-1}`, with `l = m_b` on the residue
of `l`. Under the molecular condition `ϱ_{n+2} ≤ C_mol / h`, `𝒮_p(·; n)` is almost monotone with
constant `< 2` (*The intermittent field*, Proposition 4.1(1), `structureFn_almost_monotone`), so
`𝖬_{b-1} ≤ C₂^p 𝒮_p(m_b; n)` (`robustMax_pred_le_structureFunction`, the first paragraph of the
proof of AZ Theorem 8.2); and `𝒮_p` is AZ's structure function (`structureFn_eq_structureFunction`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- **Proposition 5.4(a)** (`e.mom.window.max`): `E[S^♭_{w,e''}] ≤ C^p 𝒮_p(l; n)` for every window
`w` of scale `l ≥ n + 2` and top `l̄ ≥ l`, with `S^♭_{w,e''} = max_{l ≤ l' ≤ l̄} S*_{w,e''}(a_{l'})`
the `flatObservable` (the maximal observable of AZ Definition 8.1 with `e''` in place of `e'`). The
constants `c₀`, `C` depend only on the data and `C_δ`; the threshold `γ_♭` also on `C_mol`; the
range is `2 ≤ p ≤ c (γ h)^{-1/2}`, `ϱ_{n+2} ≤ C_mol / h` for every `c ≤ c₀`. -/
theorem qiwinA_window_max (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Cδ₀ : ℝ, 1 ≤ Cδ₀ ∧ ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ C ∧
    ∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γflat : ℝ, 0 < γflat ∧ γflat ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e'' : Vec d, Book.Ch02.vecNorm e'' = 1 →
    ∀ (w : Window d) (hl : n + 2 ≤ w.scale) (lbar : ℤ), w.scale ≤ lbar →
      ∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e'' p lbar w ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C ^ p) * structureFn M e'' p w.scale n hl := by
  have : NeZero d := ⟨by omega⟩
  have hcs : cstar ∈ Set.Ioc 0 (3 / 2) := hcstar
  have hκ' : κ ∈ Set.Ioo (2 / 3) 1 := hκ
  obtain ⟨C₁, hC₁, cb₁, hcb₁, Cδ₀, hCδ₀, Hflat⟩ := qiwinA_flat_le_robustMax d hd hcs hκ'
  obtain ⟨C₂, hC₂, cb₂, hcb₂, Hrob⟩ := Exports.robustMax_pred_le_structureFunction d hd hcs hκ'
  obtain ⟨c₃, γhat, C₃, Hstar, hc₃, hc₃1, hγhat, hγhat1, hC₃, hHstar, Hmono⟩ :=
    structureFn_almost_monotone d hd cstar hcstar κ hκ
  refine ⟨Cδ₀, hCδ₀, fun Cδ hCδ ↦ ?_⟩
  obtain ⟨c₁, hc₁, Hflat⟩ := Hflat Cδ hCδ (min cb₁ cb₂) ⟨lt_min hcb₁.1 hcb₂.1, min_le_left ..⟩
  obtain ⟨c₂, hc₂, Hrob⟩ := Hrob (min cb₁ cb₂) ⟨lt_min hcb₁.1 hcb₂.1, min_le_right ..⟩
  refine ⟨min (min c₁ c₂) c₃, C₁ * C₂, lt_min (lt_min hc₁.1 hc₂.1) hc₃,
    (min_le_right ..).trans hc₃1, one_le_mul_of_one_le_of_one_le hC₁ hC₂, fun c hc hcc Cmol hCmol ↦ ?_⟩
  obtain ⟨γf, hγf, Hflat⟩ := Hflat c ⟨hc, hcc.trans ((min_le_left ..).trans (min_le_left ..))⟩
  obtain ⟨γr, hγr, Hrob⟩ := Hrob c ⟨hc, hcc.trans ((min_le_left ..).trans (min_le_right ..))⟩
  obtain ⟨γb, hγb, hγb1, Hblock⟩ := Range.exists_block_length_threshold hκ.1 (Hstar * (1 + Cmol))
    (a := 1) one_pos 0 one_pos
  refine ⟨min (min γf γr) (min γhat γb), lt_min (lt_min hγf.1 hγr.1) (lt_min hγhat hγb),
    ((min_le_right ..).trans (min_le_right ..)).trans hγb1, ?_⟩
  intro γ hγ hγle M hM hrot p hp hpc n hmol e'' he w hl lbar hlbar
  obtain rfl : M.gamma = γ := hM.1
  have hγf' : M.gamma ≤ γf := hγle.trans ((min_le_left ..).trans (min_le_left ..))
  have hγr' : M.gamma ≤ γr := hγle.trans ((min_le_left ..).trans (min_le_right ..))
  have hγhat' : M.gamma ≤ γhat := hγle.trans ((min_le_right ..).trans (min_le_left ..))
  have hγb' : M.gamma ≤ γb := hγle.trans ((min_le_right ..).trans (min_le_right ..))
  have hγ256 : M.gamma ≤ 1 / 256 := hγhat'.trans hγhat1
  -- the block length
  have hbl0 : 0 ≤ blockLength κ M.gamma :=
    Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  let h : ℕ := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg hbl0
  have hhR : ((blockLength κ M.gamma : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hblk : Hstar * (1 + Cmol) ≤ h := (Hblock M.gamma hγ hγb' h hh).1
  have hh1 : 1 ≤ (h : ℝ) := hblk.trans' (one_le_mul_of_one_le_of_one_le hHstar (by linarith))
  have hhpos : 0 < h := by exact_mod_cast hh1
  have hX : 0 ≤ (M.gamma * blockLength κ M.gamma) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le (by exact_mod_cast hbl0)) _
  have hmol' : molecularRatio M.nu M.gamma cstar (n + 2) ≤ Cmol :=
    hmol.trans (div_le_self hCmol (by rw [hhR]; exact hh1))
  -- almost monotonicity
  obtain ⟨hpos, hmono, hK⟩ := Hmono Cmol hCmol M.gamma hγ hγhat' (by rw [hhR]; exact hblk) M hM hrot n
    hmol' p hp ((hpc.trans (mul_le_mul_of_nonneg_right (hcc.trans ((min_le_right ..))) hX))) e'' he
  have hbr : ∀ (s : ℤ) (hs : n + 2 ≤ s),
      structureFn M e'' p s n hs = structureFunction M n e'' e'' p s := fun s hs ↦
    structureFn_eq_structureFunction d hd cstar hcstar M.gamma ⟨hγ, hγ256⟩ M hM hrot n e'' e''
      he he p hp s hs
  -- the residue of the scale of the window
  let t : ℕ := (w.scale - (n + 2)).toNat
  let r : ℕ := t % h
  let b : ℕ := t / h
  have hr : r < (blockLength κ M.gamma).toNat := Nat.mod_lt _ hhpos
  have hV : w.scale = residueScale n h r b := by
    have h1 : (t : ℤ) = w.scale - (n + 2) := Int.toNat_of_nonneg (by linarith)
    have h2 : (r : ℤ) + h * b = t := by exact_mod_cast Nat.mod_add_div t h
    unfold residueScale
    linarith [mul_comm (h : ℤ) (b : ℤ)]
  let r' : Fin (blockLength κ M.gamma).toNat := ⟨r, hr⟩
  have hsa : ∀ a : ℕ, n + 2 ≤ n + 2 + (r : ℤ) + a * blockLength κ M.gamma := fun a ↦ by
    have : (0 : ℤ) ≤ (r : ℤ) + a * blockLength κ M.gamma := by positivity
    linarith
  have hpos' : ∀ (s : ℤ) (hs : n + 2 ≤ s), 0 < structureFunction M n e'' e'' p s ∧
      structureFunction M n e'' e'' p s < ⊤ := fun s hs ↦ by
    rw [← hbr s hs]; exact hpos s hs
  have hmono' : ∀ (s s' : ℤ) (hs' : n + 2 ≤ s') (hss' : s' ≤ s),
      blockLength κ M.gamma ∣ s - s' ∨ s' = n + 2 → structureFunction M n e'' e'' p s' ≤
        ENNReal.ofReal (Real.exp (C₃ * p * Real.sqrt M.gamma)) *
          structureFunction M n e'' e'' p s := fun s s' hs' hss' hd ↦ by
    rw [← hbr s' hs', ← hbr s (hs'.trans hss')]; exact hmono s s' hs' hss' hd
  have hAM : AlmostMonotone M n e'' e'' p κ r' (Real.exp (C₃ * p * Real.sqrt M.gamma)) b := by
    intro a a' haa' _
    refine ⟨(hpos' _ (hsa a)).1, (hpos' _ (hsa a)).2, ?_, ?_⟩
    · exact hmono' _ _ (hsa a) (by gcongr) (Or.inl ⟨(a' : ℤ) - a, by ring⟩)
    · exact hmono' _ _ (le_refl (n + 2)) (hsa a') (Or.inr rfl)
  have hrob := Hrob ⟨hγ, hγr', hp, hpc⟩ M hM hrot n e'' e'' he he r' _ b hK.le hAM
  have hf := Hflat ⟨hγ, hγf', hp, hpc⟩ M hM hrot h hh n r hr e'' he b w hV lbar hlbar
  have hscale : w.scale = residueScale n (blockLength κ M.gamma) (r' : ℕ) b := by
    rw [hV, hh]
  calc _ ≤ _ := hf
    _ ≤ ENNReal.ofReal (C₁ ^ p) * (ENNReal.ofReal (C₂ ^ p) *
        structureFunction M n e'' e'' p (residueScale n (blockLength κ M.gamma) (r' : ℕ) b)) :=
      mul_le_mul' le_rfl hrob
    _ = _ := by
      rw [hbr w.scale hl, hscale, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]

end QuenchedIntermittency
