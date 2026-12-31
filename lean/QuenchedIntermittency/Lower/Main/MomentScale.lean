module

public import IntermittentField.Frozen.Defs.structureFn
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.Parameters
import QuenchedIntermittency.Lower.Main.Residue
import QuenchedIntermittency.Moments.Scales.Near.Main
import QuenchedIntermittency.Moments.Scales.Residue.Main

/-! # Structure functions at the retained scale

The two estimates of Lemma 5.5 give the structure-function ratio in
the conclusion of Theorem 3.1, `05-lower.tex:42`. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Compare the structure function at the good-cell window scale to that
at the original outer scale, using the last aligned scale below the window. -/
theorem qilowC_moment_scale (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c Cexp Cr : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ Cexp ∧ 1 ≤ Cr ∧
      ∀ Cmol ≥ (0 : ℝ), ∃ Γ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c Γ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ), molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (e' : Vec d), vecNorm e' = 1 →
      ∀ {m l kin : ℤ}, ∀ (hm : n + 2 ≤ m) (hl : n + 2 ≤ l + 2),
        l + 2 ≤ m → n + kin ≤ l → blockLength κ γ < kin →
      ENNReal.ofReal (Cr ^ (-p) *
        (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / blockLength κ γ) * ((m - l : ℤ) : ℝ)))) *
        structureFn M e' p m n hm ≤ structureFn M e' p (l + 2) n hl := by
  obtain ⟨ca, C, hca, hca₁, hC, HA⟩ := Moments.qiscaleA_residue d hd cstar hcstar κ hκ
  obtain ⟨cb, D, hcb, hcb₁, hD, HB⟩ := Moments.qiscaleB_near d hd hcstar hκ
  let c := min ca cb
  have hc : 0 < c := lt_min hca hcb
  have hc₁ : c ≤ 1 := (min_le_left ..).trans hca₁
  let L := Real.log 3
  have hL : 0 < L := Real.log_pos (by norm_num)
  let Cexp := max 1 (2 * ((d : ℝ) + 2) * C / L)
  have hCe : 1 ≤ Cexp := le_max_left ..
  let B := C + L * (1 + Cexp)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let Cr := D * Real.exp B
  have hCr : 1 ≤ Cr := one_le_mul_of_one_le_of_one_le hD (Real.one_le_exp hB)
  refine ⟨c, Cexp, Cr, hc, hc₁, hCe, hCr, fun Cmol hmol ↦ ?_⟩
  obtain ⟨Γa, hΓa, hΓa', HA⟩ := HA Cmol hmol
  obtain ⟨Γb, hΓb, HB⟩ := HB Cmol hmol
  let Γ := min Γa Γb
  have hΓ := (min_le_left Γa Γb).trans hΓa'
  refine ⟨Γ, ⟨lt_min hΓa hΓb.1, hΓ⟩, ?_⟩
  intro γ p hr M hM hR n hρ e' he m l kin hm hl hml hln hkin
  let h := blockLength κ γ
  obtain ⟨hcast, h4, hph, _, hps, _⟩ :=
    AnomalousScaling.Proof.recurrence_blockLength_range hκ.1 hc hc₁ hΓ hr
  obtain ⟨hγ, hγΓ, hp, hpmax⟩ := hr
  have hh : 0 < h := by change 0 < blockLength κ γ; omega
  have hh₁ : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hhR : (0 : ℝ) < h := zero_lt_one.trans_le hh₁
  have hph' : p ^ 2 * γ * (h : ℝ) ≤ 1 := by
    change (h.toNat : ℤ) = h at hcast
    rw [← hcast, Int.cast_natCast]
    exact hph.trans (pow_le_one₀ hc.le hc₁)
  let m₁ := m - ⌈((m - l - 2 : ℤ) : ℝ) / (h : ℝ)⌉ * h
  obtain ⟨hdvd, hlo, hhi, hspan, hm₁, hm₁m⟩ := qilowC_residue_start hh hml hln hkin
  let r := ((m₁ - (n + 2)) % h).toNat
  let b₁ := ((m₁ - (n + 2)) / h).toNat
  let b := ((m - (n + 2)) / h).toNat
  have hr₀ : (r : ℤ) = (m₁ - (n + 2)) % h := Int.toNat_of_nonneg (Int.emod_nonneg _ hh.ne')
  have hrh : (r : ℤ) < h := hr₀.trans_lt (Int.emod_lt_of_pos _ hh)
  have hb₁ : (b₁ : ℤ) = (m₁ - (n + 2)) / h := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hh.le)
  have hb : (b : ℤ) = (m - (n + 2)) / h := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hh.le)
  have hrm : (m - (n + 2)) % h = (r : ℤ) := by
    rw [hr₀]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
    rw [show (m - (n + 2)) - (m₁ - (n + 2)) = m - m₁ by ring]
    exact Int.emod_eq_zero_of_dvd hdvd
  have he₁ : m₁ = n + 2 + r + b₁ * h := by
    rw [hr₀, hb₁, add_assoc, mul_comm _ h, Int.emod_add_mul_ediv]
    ring
  have hem : m = n + 2 + r + b * h := by
    rw [← hrm, hb, add_assoc, mul_comm _ h, Int.emod_add_mul_ediv]
    ring
  have hb₁b : b₁ ≤ b := by
    have hle : (b₁ : ℤ) ≤ b := by
      rw [hb₁, hb]
      exact Int.ediv_le_ediv hh (show m₁ - (n + 2) ≤ m - (n + 2) by omega)
    exact_mod_cast hle
  have hrangeA : p ≤ ca * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hpmax.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  have hrangeB : (γ, p) ∈ admissibleRange κ cb Γb :=
    ⟨hγ, hγΓ.trans (min_le_right ..), hp,
      hpmax.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))⟩
  have hm₁' : n + 2 ≤ m₁ := hm₁.le
  let S₁ := structureFn M e' p m₁ n hm₁'
  let S := structureFn M e' p m n hm
  obtain ⟨hS₁, hS₁t, hS, hSt, hlog⟩ := HA γ hγ (hγΓ.trans (min_le_left ..)) M hM hR
    p hp hrangeA n hρ e' he r hrh b₁ b hb₁b m₁ m hm₁' hm he₁ hem
  change 0 < S₁ at hS₁
  change S₁ < ⊤ at hS₁t
  change 0 < S at hS
  change S < ⊤ at hSt
  let A := growthExponent d p
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hAlo, hAhi, hAp⟩ := Range.growth_exponent_bounds hp hdR
  change p ^ 2 / (2 * ((d : ℝ) + 2)) ≤ A at hAlo
  change A ≤ p ^ 2 / 4 at hAhi
  change p ≤ 2 * A at hAp
  have hA : 0 ≤ A := by linarith only [hAp, hp]
  refine le_trans ?_ (HB hrangeB M hM hR hM.2.2 n hρ e' he (l + 2) m₁ hl hm₁' (by
    rw [abs_of_nonneg hlo]; exact hhi.le)).1
  let E := γ * A * (1 + Cexp / h)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbudget : C * p ^ 2 ≤ L * Cexp * A := by
    have hc := (div_le_iff₀ hL).1 (show 2 * ((d : ℝ) + 2) * C / L ≤ Cexp from le_max_right ..)
    have ha := (div_le_iff₀ (by positivity : 0 < 2 * ((d : ℝ) + 2))).1 hAlo
    calc
      _ ≤ C * (A * (2 * ((d : ℝ) + 2))) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 2 * ((d : ℝ) + 2) * C * A := by ring
      _ ≤ _ := by simpa only [mul_comm L Cexp] using mul_le_mul_of_nonneg_right hc hA
  have hdiff : ((m - m₁ : ℤ) : ℝ) = ((b : ℝ) - b₁) * (h : ℝ) := by
    have e : m - m₁ = ((b : ℤ) - b₁) * h := by rw [he₁, hem]; ring
    exact_mod_cast e
  have hbR : (b₁ : ℝ) ≤ b := by exact_mod_cast hb₁b
  have htau := ((tau_properties cstar hcstar γ ⟨hγ, hγΓ.trans hΓ⟩ M.nu M.nu_pos).2.1 m₁
    (m - m₁).toNat).2
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hm₁m)] at htau
  have hclock := mul_le_mul_of_nonneg_left htau hA
  have herror := mul_le_mul_of_nonneg_right hbudget
    (mul_nonneg (sub_nonneg.mpr hbR) hγ.le)
  have hlog' : Real.log (S.toReal / S₁.toReal) ≤ C + L * E * ((m - m₁ : ℤ) : ℝ) := by
    have hs := mul_le_mul_of_nonneg_left hps (show 0 ≤ C by positivity)
    have hlog₀ := le_abs_self _ |>.trans hlog
    change Real.log (S.toReal / S₁.toReal) - A * tau M.nu γ cstar m₁ (m - m₁).toNat ≤ _ at hlog₀
    change A * tau M.nu γ cstar m₁ (m - m₁).toNat ≤ A * (L * γ * ((m - m₁ : ℤ) : ℝ)) at hclock
    dsimp only [E]
    rw [hdiff] at hclock ⊢
    have e : L * (γ * A * (1 + Cexp / (h : ℝ))) * (((b : ℝ) - b₁) * (h : ℝ)) =
        A * (L * γ * (((b : ℝ) - b₁) * (h : ℝ))) + L * Cexp * A * (((b : ℝ) - b₁) * γ) := by
      field_simp
    rw [e]
    linarith only [hs, hlog₀, hclock, herror]
  have hblock : E * h ≤ 1 + Cexp := by
    have hmain : γ * A * (h : ℝ) ≤ 1 := by
      have q := mul_le_mul_of_nonneg_right hAhi (mul_nonneg hγ.le hhR.le)
      linarith only [q, hph']
    rw [show E * (h : ℝ) = (γ * A * h) * (1 + Cexp / h) by dsimp [E]; ring]
    refine (mul_le_mul_of_nonneg_right hmain (by positivity)).trans ?_
    rw [one_mul]
    exact add_le_add_right (div_le_self (show 0 ≤ Cexp by linarith only [hCe]) hh₁) 1
  have hlog'' : Real.log (S.toReal / S₁.toReal) ≤ B * p + L * E * ((m - l : ℤ) : ℝ) := by
    change m - m₁ ≤ m - l + h at hspan
    have hspanR : ((m - m₁ : ℤ) : ℝ) ≤ ((m - l : ℤ) : ℝ) + (h : ℝ) := by exact_mod_cast hspan
    have hspan' := mul_le_mul_of_nonneg_left hspanR (mul_nonneg hL.le hE)
    have hblock' := mul_le_mul_of_nonneg_left hblock hL.le
    have hBp := mul_le_mul_of_nonneg_left (show 1 ≤ p by linarith only [hp]) hB
    dsimp only [B] at hBp ⊢
    linarith only [hlog', hspan', hblock', hBp]
  have hSpos := ENNReal.toReal_pos hS.ne' hSt.ne
  have hS₁pos := ENNReal.toReal_pos hS₁.ne' hS₁t.ne
  have hratio : Real.exp (-(B * p + L * E * ((m - l : ℤ) : ℝ))) * S.toReal ≤ S₁.toReal := by
    have hh := Real.exp_le_exp.2 hlog''
    rw [Real.exp_log (div_pos hSpos hS₁pos)] at hh
    have ht := (div_le_iff₀ hS₁pos).1 hh
    rwa [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _), mul_comm]
  rw [neg_add, Real.exp_add, ← mul_neg B p, Real.exp_mul B, mul_assoc L, ← mul_neg L,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)] at hratio
  change ENNReal.ofReal (Cr ^ (-p) * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ)))) * S ≤
    ENNReal.ofReal (D ^ (-p)) * S₁
  rw [show Cr = D * Real.exp B from rfl, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    mul_assoc, ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.ofReal_toReal hSt.ne, ← ENNReal.ofReal_toReal hS₁t.ne,
    ← ENNReal.ofReal_mul (show 0 ≤ Real.exp B ^ (-p) * (3 : ℝ) ^ (-(E * ((m - l : ℤ) : ℝ))) by positivity)]
  exact ENNReal.ofReal_le_ofReal hratio

/-- Substituting the aligned-scale moment bound into the retained-cell
estimate gives the exponent of Theorem 3.1. Here `L = m - l` and
`D = m - m' + k`. -/
theorem qilowC_moment_substitution {d : ℕ} (hd : 2 ≤ d) {p γ h Cexp c Cr η L D : ℝ}
    (hp : 2 ≤ p) (hγ : 0 ≤ γ) (hh : 0 < h) (hCexp : 1 ≤ Cexp)
    (hc : 0 ≤ c) (hCr : 0 < Cr) (hη : 0 ≤ η) (hLD : L ≤ D) {Sm Sl X : ℝ≥0∞}
    (hscale : ENNReal.ofReal (Cr ^ (-p) *
      (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / h) * L))) * Sm ≤ Sl)
    (hcell : ENNReal.ofReal (c ^ p * η ^ (p / 2) * (3 : ℝ) ^ (γ * (p / 2) * L)) * Sl ≤ X) :
    ENNReal.ofReal ((c / Cr) ^ p * η ^ (p / 2) *
      (3 : ℝ) ^ (-(γ * (growthExponent d p * (1 + Cexp / h) - p / 2) * D))) * Sm ≤ X := by
  let A := growthExponent d p
  let E := A * (1 + Cexp / h) - p / 2
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hA := (Range.growth_exponent_bounds hp hdR).2.2
  change p ≤ 2 * A at hA
  have hE : 0 ≤ γ * E := by
    have ha : 0 ≤ A := by linarith only [hp, hA]
    have hprod : 0 ≤ A * (Cexp / h) := by positivity
    apply mul_nonneg hγ
    dsimp only [E]
    linarith only [hA, hprod]
  have hlower : ENNReal.ofReal ((c / Cr) ^ p * η ^ (p / 2) * (3 : ℝ) ^ (-(γ * E * D))) ≤
      ENNReal.ofReal ((c / Cr) ^ p * η ^ (p / 2) * (3 : ℝ) ^ (-(γ * E * L))) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (mul_le_mul_of_nonneg_left hLD hE))) (by positivity))
  refine (mul_le_mul' hlower (le_refl Sm)).trans ?_
  have hprod : (c / Cr) ^ p * η ^ (p / 2) * (3 : ℝ) ^ (-(γ * E * L)) =
      (c ^ p * η ^ (p / 2) * (3 : ℝ) ^ (γ * (p / 2) * L)) *
        (Cr ^ (-p) * (3 : ℝ) ^ (-(γ * A * (1 + Cexp / h) * L))) := by
    rw [Real.div_rpow hc hCr.le, Real.rpow_neg hCr.le, div_eq_mul_inv,
      show -(γ * E * L) = γ * (p / 2) * L + -(γ * A * (1 + Cexp / h) * L) by dsimp [E]; ring,
      Real.rpow_add (by norm_num)]
    ring
  rw [hprod, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact (mul_le_mul' le_rfl hscale).trans hcell

end QuenchedIntermittency
