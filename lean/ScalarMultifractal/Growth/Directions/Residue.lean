module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import AnomalousScaling.Prelim.Pullback.Haar
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Inviscid.Cells.Structure
import ScalarMultifractal.Growth.Directions.Monotone
import ScalarMultifractal.Growth.Directions.Viscous

/-!
# Almost monotonicity in the outer scale at small viscosity

The inviscid structure function is finite, positive and nondecreasing in the depth. Since the
structure function at positive viscosity converges to it, on finitely many scales it is monotone up
to the factor `3/2` once the viscosity is small. No growth estimate is used.
-/

public section

open MeasureTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Growth

/-- For fixed scales, the condition `AlmostMonotone` with the factor `3/2` holds for all
sufficiently small viscosities, at every order `s ≥ 1`. -/
theorem exists_eventually_almostMonotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s : ℝ, 1 ≤ s → ∀ e : Vec d, Book.Ch02.vecNorm e = 1 →
      ∀ (κ : ℝ) (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ),
        ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
          AlmostMonotone { M with nu := ν.1, nu_pos := ν.2 } n e e s κ r (3 / 2) b := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exjoin_structure_limit d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := exists_inviscidStructureFn_monotone d hd cstar hcstar
  obtain ⟨γ3, h3, H3⟩ := scale_face d hd cstar hcstar
  -- the finiteness of the inviscid structure function: the threshold depends only on the data
  obtain ⟨γ4, h4, H4⟩ := ivcells_structure_of_one_le d hd cstar hcstar
  refine ⟨min (min γ1 γ2) (min γ3 γ4), lt_min (lt_min h1 h2) (lt_min h3 h4), ?_⟩
  intro γ hγ hle M hM hrot s hs e he κ n r b
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  have hs0 : 0 < s := by linarith
  have hh : 0 < blockLength κ M.gamma := by have := r.2; omega
  -- the comparison of two outer scales `l ≤ l'`
  have hpair : ∀ l l' : ℤ, ∀ (hl : n + 2 ≤ l) (hll : l ≤ l'),
      ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e s l n hl ≤ ENNReal.ofReal (3 / 2) *
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e s l' n (hl.trans hll) := by
    intro l l' hl hll
    have hmono := (H2 γ hγ hle2 M hM hrot s hs e he).1 (l - n) (l' - n) (by omega) (by omega)
    have hlow := (H2 γ hγ hle2 M hM hrot s hs e he).2 (l' - n) (by omega)
    have hfin := (H4 γ hγ hle4 M hM hrot e he s hs l' n (hl.trans hll)).2
    have hpos : 0 < inviscidStructureFn M e s (l' - n) (by omega) :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hlow
    have hlt : inviscidStructureFn M e s (l - n) (by omega) <
        ENNReal.ofReal (3 / 2) * inviscidStructureFn M e s (l' - n) (by omega) := by
      refine hmono.trans_lt ?_
      calc _ = 1 * inviscidStructureFn M e s (l' - n) (by omega) := (one_mul _).symm
        _ < _ := (ENNReal.mul_lt_mul_iff_left hpos.ne' hfin.ne).2
            (ENNReal.one_lt_ofReal.2 (by norm_num))
    exact ((H1 γ hγ hle1 M hM hrot e he s hs0 l n hl).eventually_lt
      (ENNReal.Tendsto.const_mul (H1 γ hγ hle1 M hM hrot e he s hs0 l' n (hl.trans hll))
        (Or.inr ENNReal.ofReal_ne_top)) hlt).mono fun _ h ↦ h.le
  have hscale : ∀ a : ℕ, n + 2 ≤ n + 2 + r + a * blockLength κ M.gamma := fun a ↦ by
    have : 0 ≤ (a : ℤ) * blockLength κ M.gamma := by positivity
    omega
  have hscale' : ∀ a a' : ℕ, a ≤ a' →
      n + 2 + r + a * blockLength κ M.gamma ≤ n + 2 + r + a' * blockLength κ M.gamma := by
    intro a a' ha
    have : (a : ℤ) * blockLength κ M.gamma ≤ a' * blockLength κ M.gamma :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hh.le
    omega
  have hev : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
      ∀ a' ∈ Set.Iic b, ∀ a ∈ Set.Iic b, ∀ ha : a ≤ a',
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e s
            (n + 2 + r + a * blockLength κ M.gamma) n (hscale a) ≤ ENNReal.ofReal (3 / 2) *
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e s
            (n + 2 + r + a' * blockLength κ M.gamma) n (hscale a') ∧
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e s (n + 2) n le_rfl ≤
          ENNReal.ofReal (3 / 2) * structureFn { M with nu := ν.1, nu_pos := ν.2 } e s
            (n + 2 + r + a' * blockLength κ M.gamma) n (hscale a') := by
    refine (Set.finite_Iic b).eventually_all.2 fun a' _ ↦
      (Set.finite_Iic b).eventually_all.2 fun a _ ↦ eventually_all.2 fun ha ↦ ?_
    exact (hpair _ _ (hscale a) (hscale' a a' ha)).and (hpair _ _ le_rfl (hscale a'))
  filter_upwards [hev] with ν hν a a' haa' ha'
  have hstr : ∀ (l : ℤ) (hl : n + 2 ≤ l),
      structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e e s l =
        structureFn { M with nu := ν.1, nu_pos := ν.2 } e s l n hl := fun l hl ↦
    structureFunction_eq_cellAvg_of_pos { M with nu := ν.1, nu_pos := ν.2 } hrot hl he he hs0
  have hvis := structureFn_directions d hd cstar hcstar s γ
    { M with nu := ν.1, nu_pos := ν.2 } hM hrot s hs le_rfl e he
    (n + 2 + r + a * blockLength κ M.gamma) n (hscale a)
  have hlow := (H3 γ hγ hle3 { M with nu := ν.1, nu_pos := ν.2 } hM hrot e he s hs).1
    (n + 2 + r + a * blockLength κ M.gamma) n (hscale a)
  have h := hν a' ha' a (haa'.trans ha') haa'
  change 0 < structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e e s
      (n + 2 + r + a * blockLength κ M.gamma) ∧ structureFunction
      { M with nu := ν.1, nu_pos := ν.2 } n e e s (n + 2 + r + a * blockLength κ M.gamma) < ⊤ ∧
    structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e e s
        (n + 2 + r + a * blockLength κ M.gamma) ≤ ENNReal.ofReal (3 / 2) * structureFunction
        { M with nu := ν.1, nu_pos := ν.2 } n e e s (n + 2 + r + a' * blockLength κ M.gamma) ∧
    structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e e s (n + 2) ≤
      ENNReal.ofReal (3 / 2) * structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e e s
        (n + 2 + r + a' * blockLength κ M.gamma)
  rw [hstr _ (hscale a), hstr _ (hscale a'), hstr _ le_rfl]
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hlow,
    hvis.2.2.2.2.2.1.trans_lt hvis.2.2.2.1, h.1, h.2⟩

end ScalarMultifractal.Growth
