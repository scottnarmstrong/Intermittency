module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Exponents.Existence.Seq
public import Mathlib.Topology.Order.Lattice
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Frozen.structureFn_eq_structureFunction
import IntermittentField.Inviscid.Limit.Dict

/-!
# The inviscid structure function by depth, and the limit of the running maximum

`sections/12-order.tex:79, 90`: `𝒮⁰_p(N)` is nondecreasing in the depth `N`, so as `ν ↓ 0` the
running maximum `max_{n + 2 ≤ l' ≤ l} 𝒮^ν_p(l'; n)` converges to `𝒮⁰_p(l - n)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- `𝒮⁰_p(N)` is nondecreasing in `N`. -/
theorem order_exexistSeq_monotone (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → Monotone (exexistSeq M e' p) := by
  obtain ⟨γA, hγA, H⟩ := exconv_inviscidStructureFn_mono_of_one_le d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot e' he p hp ↦ monotone_nat_of_le_succ fun N ↦ ?_⟩
  rcases le_or_gt 2 N with hN | hN
  · have h := H γ hγ hle M hM hrot e' he p hp (N : ℤ) (by exact_mod_cast hN)
    rwa [exexistSeq_eq M e' p _ rfl, exexistSeq_eq M e' p (N := N + 1) (n := N + 1) _ (by omega)] at h
  · refine le_of_eq ?_
    unfold exexistSeq
    congr 1
    omega

/-- The running maximum converges to `𝒮⁰_p(l - n)` as `ν ↓ 0`. -/
theorem order_tendsto_structureMax (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → ∀ (n l : ℤ) (N : ℕ), 2 ≤ N → l - n = N →
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ (Finset.Icc (n + 2) l).sup
          (structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e' e' p))
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (exexistSeq M e' p N)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, HL⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, HM⟩ := order_exexistSeq_monotone d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (1 / 256), by positivity, ?_⟩
  intro γ hγ hle M hM hrot e' he p hp n l N hN hl
  have hle₁ := hle.trans ((min_le_left ..).trans (min_le_left ..))
  have hle₂ := hle.trans ((min_le_left ..).trans (min_le_right ..))
  have hle₃ := hle.trans (min_le_right ..)
  have hmono := HM γ hγ hle₂ M hM hrot e' he p (one_le_two.trans hp)
  have hlim (k : ℤ) (hk : k ∈ Finset.Icc (n + 2) l) :
      Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        structureFunction { M with nu := ν.1, nu_pos := ν.2 } n e' e' p k)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 (exexistSeq M e' p (k - n).toNat)) := by
    have hk₂ : n + 2 ≤ k := (Finset.mem_Icc.1 hk).1
    rw [← exexistSeq_eq M e' p (N := k - n) (by omega) (by omega)]
    refine (HL γ hγ hle₁ M hM hrot e' he p hp k n hk₂).congr fun ν ↦ ?_
    exact structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hle₃⟩
      { M with nu := ν.1, nu_pos := ν.2 } hM hrot n e' e' he he p hp k hk₂
  have hsup : (Finset.Icc (n + 2) l).sup (fun k ↦ exexistSeq M e' p (k - n).toNat) =
      exexistSeq M e' p N := by
    refine le_antisymm (Finset.sup_le fun k hk ↦ hmono ?_) ?_
    · have := (Finset.mem_Icc.1 hk).2
      omega
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun k ↦ exexistSeq M e' p (k - n).toNat)
        (Finset.mem_Icc.2 ⟨by omega, le_refl l⟩))
      rw [show (l - n).toNat = N by omega]
  rw [← hsup]
  exact Tendsto.finset_sup_nhds_apply hlim

/-- There is a sequence of positive viscosities which tends to `0`. -/
theorem order_exists_seq_viscosity : ∃ ν : ℕ → {v : ℝ // 0 < v},
    Tendsto ν atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  have := ivlim_neBot
  exact exists_seq_tendsto _

end QuenchedIntermittency
