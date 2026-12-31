module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Frozen.truncateShells_mem_omegaReg
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Conventions.Frob.Pos
import IntermittentField.Inviscid.Cell.Cover
import IntermittentField.Zero.Cells.Seq
import QuenchedIntermittency.Frozen.structureFn_scale_comparison
import QuenchedIntermittency.Lower.Cells.Main
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import ScalarMultifractal.Forced.CellLoad.Numbers
import ScalarMultifractal.Forced.LowerEvent.Event
import ScalarMultifractal.Forced.LowerEvent.Moment
import ScalarMultifractal.Forced.LowerEvent.Numbers
import ScalarMultifractal.Forced.Resolvent.Bounds
import ScalarMultifractal.Forced.Resolvent.LoadSize
import ScalarMultifractal.Forced.Trunc.Main

/-! # The lower bound on one event, with finitely many large shells (Lemma 13.5(a))

Source: `sections/14-forced.tex:120-126, 134-158`, for the sample without its shells above `K`,
uniformly in `K ≥ m' + 1`. The cube is `U = 3^{m'} y + □_{m'}`. The event does not depend on `f`:
only the bounds `c_f ≥ ‖f‖_∞` and `c₂ ≥ ‖f‖₂` enter, through the threshold `k₁`, which is chosen
before the model and its viscosity. The sample `ω` is the one whose stream enters the equation, that
is, the reversed shells of the paper. -/

public section

open MeasureTheory Homogenization TopologicalSpace Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim IntermittentField LagrangianIntermittency
  QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The final constant: `c = (c_w/2) √(c₁ a) / (3 √d C)`. -/
private theorem lower_constant_le {p cw c₁ a C X : ℝ} (hp : 2 ≤ p) (hcw : 0 < cw) (hc₁ : 0 < c₁)
    (ha : 0 < a)
    (hC : 0 < C) (hX : 0 ≤ X) (hd : 0 < d) :
    (cw / 2 * Real.sqrt (c₁ * a) / (3 * Real.sqrt d * C)) ^ p * X ^ (p / 2) *
      ((d : ℝ) ^ (p / 2) * (2 * C ^ p)) ≤
      4 / 5 * (cw / 2) ^ p * (c₁ * (a * X)) ^ (p / 2) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsq {t : ℝ} (ht : 0 ≤ t) : t ^ (p / 2) = Real.sqrt t ^ p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
    congr 1
    ring
  have h9 : (9 : ℝ) ≤ 3 ^ p := by
    calc (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  rw [← mul_assoc c₁, Real.mul_rpow (by positivity) hX, hsq hd'.le,
    hsq (by positivity : 0 ≤ c₁ * a),
    Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hC.le,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have hs : 0 < Real.sqrt d ^ p := by positivity
  have hCp : 0 < C ^ p := by positivity
  set N := (cw / 2) ^ p * Real.sqrt (c₁ * a) ^ p * X ^ (p / 2)
  have hN : 0 ≤ N := by positivity
  calc _ = 2 * N / 3 ^ p := by simp only [N]; field_simp
    _ ≤ 2 * N / 9 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h9
    _ ≤ 4 / 5 * N := by linarith only [hN]
    _ = _ := by simp only [N]; ring

/-- The size of the load of a cell at scale `L ≤ m' - s`, on all subcubes. -/
private theorem cell_load_size_le {γ K C c : ℝ} {m' s L : ℤ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hK : 0 < K)
    (hC : 0 < C)
    (hc : 0 ≤ c) (hL : L ≤ m' - s) {σ : ℤ → ℝ} (hσ₀ : ∀ r, 0 < σ r)
    (hσ : ∀ r : ℤ, (σ r)⁻¹ ≤ K * Real.sqrt γ * (3 : ℝ) ^ (-(γ * (r : ℝ)))) {x₀ x : Vec d}
    {F : Vec d → Vec d}
    (hF : holderHalfSeminorm (cube x₀ L) F ≤ ENNReal.ofReal (C * (3 : ℝ) ^ ((L : ℝ) / 2) * c))
    {r : ℤ} (hr : r ≤ L)
    (hsub : cube x r ⊆ cube x₀ L) :
    sizeDelta σ r (cube x r) F ≤
      ENNReal.ofReal (K * C * c * (3 : ℝ) ^ ((1 - γ) * (m' : ℝ)) *
        (3 : ℝ) ^ (-((1 - γ) * (s : ℝ)))) := by
  refine (sizeDelta_le_of_holder hγ.2 hK hC hc hr (hσ₀ r) (hσ r) hsub hF).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hg : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (by linarith only [hγ.2])
  have hexp : (3 : ℝ) ^ ((1 - γ) * (L : ℝ)) ≤
      (3 : ℝ) ^ ((1 - γ) * (m' : ℝ)) * (3 : ℝ) ^ (-((1 - γ) * (s : ℝ))) := by
    rw [← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h2 : (L : ℝ) ≤ m' - s := by exact_mod_cast hL
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith only [hγ.2] : 0 ≤ 1 - γ)
    linarith only [h4]
  calc _ ≤ K * 1 * ((3 : ℝ) ^ ((1 - γ) * (m' : ℝ)) * (3 : ℝ) ^ (-((1 - γ) * (s : ℝ)))) *
        (C * c) := by gcongr
    _ = _ := by ring

/-- The budget of the comparison on a cell. -/
private theorem cell_budget_le {D Cδ ε₁ ε₂ A C' Cf q g : ℝ} (hD : 1 ≤ D) (hCδ : 1 ≤ Cδ)
    (hCf : 0 < Cf) (hq : 0 < q)
    (hq1 : q ≤ 1) (hε₁ : 0 < ε₁) (h1 : D * ε₁ * Real.sqrt ((Real.sqrt A + 1) ^ 2) ≤ q / 3)
    (h2 : (D + Cδ) * C' * ε₂ ≤ q / 3) (hg : g ≤ q / (6 * Cδ * Cf)) :
    D * (ε₁ * (Real.sqrt A + 1) + C' * ε₂) + Cδ * (Cf * g * (1 + ε₁ * (Real.sqrt A + 1)) + C' *
      ε₂) ≤ q := by
  have hs : 0 ≤ Real.sqrt A + 1 := by positivity
  rw [Real.sqrt_sq hs, mul_assoc] at h1
  set X := ε₁ * (Real.sqrt A + 1)
  have hX : 0 ≤ X := by positivity
  have hX1 : X ≤ 1 := (le_mul_of_one_le_left hX hD).trans (h1.trans (by linarith only [hq1]))
  have h3 : Cδ * Cf * g ≤ q / 6 := by
    have := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ Cδ * Cf)
    refine this.trans_eq ?_
    field_simp
  have h4 : Cδ * Cf * g * (1 + X) ≤ q / 6 * (1 + X) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 := mul_le_mul_of_nonneg_left hX1 hq.le
  linarith only [h1, h2, h4, h5]

/-- A cube is not the whole space. -/
private theorem cube_ne_univ [NeZero d] (m : ℤ) (y : Fin d → ℤ)
    : cube (latticePt m y) m ≠ Set.univ := fun h ↦
  (cube_isDomain (latticePt m y) m).2.1.isCompact_closure.ne_univ (by rw [h, closure_univ])

/-- The energy density of the gradient of a resolvent, in the two notations. -/
private theorem norm_sq_eq_vecNormSq_ofLp (v : EuclideanSpace ℝ (Fin d))
    : ‖v‖ ^ 2 = vecNormSq (WithLp.ofLp v) :=
  (EuclideanSpace.real_norm_sq_eq v).trans (Finset.sum_congr rfl fun _ _ ↦ sq _)

/-- The energy of a resolvent on a set is at most `(4λ)⁻¹ ‖f‖²`. -/
private theorem resolvent_energy (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) :
    Integrable (fun x ↦ ν.1 * ‖u.2 x‖ ^ 2) ∧
      ∀ S : Set (Vec d), ∫ x in S, ν.1 * ‖u.2 x‖ ^ 2 ≤ (4 * lam)⁻¹ * ‖f‖ ^ 2 := by
  have hi : Integrable (fun x ↦ ν.1 * ‖u.2 x‖ ^ 2) :=
    ((Lp.memLp u.2).integrable_norm_pow two_ne_zero).const_mul _
  refine ⟨hi, fun S ↦ (setIntegral_le_integral hi (.of_forall fun x ↦ ?_)).trans
    (le_trans (le_of_eq ?_) (viscousResolvent_bounds hd hγ j ν hlam f u hu).2.1)⟩
  · exact mul_nonneg ν.2.le (sq_nonneg _)
  · rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]

/-- **Lemma 13.5(a), for the shells up to `K`.** The constants depend only on `d, c_*, κ`; the
threshold `k₁` only on these and on `γ, m', η, λ, c_f, c₂`, not on the model, its viscosity or the
top `K`. -/
theorem viscousResolvent_truncateShells_lowerBound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ c₂ C₁ C₆ γ0 : ℝ) (k₀ : ℕ), 0 < cflat ∧ 0 < c₀ ∧ 0 < c₂ ∧ 1 ≤ C₁ ∧ 1 ≤ C₆ ∧
      0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ (m' : ℤ) (η lam cf c2 : ℝ), 0 < η → 0 < lam →
    ∃ k₁ : ℕ, k₀ ≤ k₁ ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    let kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / blockLength κ γ → ∀ (y : Fin d → ℤ)
      (k : ℤ) (_ : (k₁ : ℤ) ≤ k) (_ : k ≤ m' - n - kin) (hkn : n + 2 ≤ m' - k + 2)
        (K : ℤ), m' + 1 ≤ K →
    ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
      ∀ ω ∈ G, ∀ (hω : ω ∈ OmegaReg d γ) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
        (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        (∀ᵐ x, |f x| ≤ cf) → ‖f‖ ≤ c2 →
        isWholeSpaceWeakResolvent hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩
          ⟨M.nu, M.nu_pos⟩ lam f u →
        η ≤ (∫ x in cube (latticePt m' y) m', M.nu * ‖u.2 x‖ ^ 2) →
        ∀ e' : Vec d, vecNorm e' = 1 →
        ENNReal.ofReal (c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2)) *
            structureFn M e' p (m' - k + 2) n hkn ≤
          ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'} fun z ↦
            vecNorm (volumeAverageVec (cube (latticePt n z) n) fun x ↦ WithLp.ofLp (u.2 x)) ^
              p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ε₀, δcnt, CX, C₆, cw, cflat₀, Cδ, K2, hCX, htriple, hC₆, hcw, hcf, hCδ, hK2, Hev⟩ :=
    exists_loaded_good_event d hd hcstar hκ
  obtain ⟨B, Cc, Cf, C', Γf, Hf, hB, hCc, hCf, hC', hΓf, -, Hcell⟩ :=
    loadedCell_numbers d hd hcstar.1 htriple hCX
  obtain ⟨Kσ, γσ, hKσ, hγσ, Hσ⟩ := sigmaBar_power_bounds d hd hcstar.1
  obtain ⟨CS, cS, hCS, hcS, HS⟩ := structureFn_scale_comparison d hd cstar hcstar κ hκ
  obtain ⟨γS, hγS, HS⟩ := HS 1 zero_le_one
  obtain ⟨CL, hCL, Hloc⟩ := viscousResolvent_truncateShells_local hd
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  set D : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) with hD
  have hD1 : 1 ≤ D := Real.one_le_rpow (by norm_num) (by positivity)
  set q : ℝ := cw / (4 * Real.sqrt d * K2 + cw) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith only [show 0 ≤ 4 * Real.sqrt d * K2 by positivity])
  have hq2 : q ≤ cw / (4 * Real.sqrt d * K2) :=
    div_le_div_of_nonneg_left hcw.le (by positivity) (by linarith only [hcw])
  set A : ℝ := (4 * B + 2) / (3 / (200 * Cc)) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨ε₁, ⟨hε₁, -⟩, hε₁B, hε₁D, -⟩ := qilowC_choose_tolerances (B := 4 * B + 2)
    (A := (Real.sqrt A + 1) ^ 2)
    (D := D) (C := 1) (εstar := 1) (by positivity) hCc (by positivity)
    (by positivity) one_pos one_pos hq0 0
  obtain ⟨b, εmax, -, hεmax, Hcell⟩ := Hcell ε₁ hε₁
  obtain ⟨-, -, -, -, -, -, -, ε₂, hε₂, hε₂m, -, -, hε₂D⟩ := qilowC_choose_tolerances (B := B)
    (A := A) (D := D + Cδ)
    (C := C') (εstar := εmax) hB hCc hA0 (by positivity) hC' hεmax.1 hq0 0
  obtain ⟨Δ, k₀, C₁, Γe, hΔ, hk25, hkb, hC₁, hΓe, Hev⟩ :=
    Hev b ε₂ ⟨hε₂.1, hε₂.2.trans (by norm_num)⟩
  have hΔ0 : 0 < Δ := by omega
  obtain ⟨γ0, hγ0, hγ0le, Hγ⟩ := qilowC_choose_disorder (κ := κ) (cflat := cflat₀)
    (Γ := min (1 / 32) (min Γf (min Γe (min γσ γS)))) (Cα := 1) (Ct := 1) (Cb := 1) (δcnt := 1)
    (CX := 1) (P := 1)
    (q₁ := q / (6 * Cδ * Cf)) (q₂ := 1) (H := Hf) hκ.1 hcf
    (lt_min (by norm_num) (lt_min hΓf (lt_min hΓe (lt_min hγσ hγS.1)))) one_pos one_pos one_pos
      one_pos one_pos one_pos
    (by positivity) one_pos hΔ0
  simp only [le_min_iff] at hγ0le
  have hc₁ : 0 < 3 / (200 * Cc) := by positivity
  refine ⟨min cflat₀ cS, lowC0 Δ, cw / 2 * Real.sqrt (3 / (200 * Cc) * (2 * Kσ)⁻¹) /
    (3 * Real.sqrt d * CS), C₁, C₆, γ0,
    k₀, lt_min hcf hcS.1, lowC0_pos hΔ0, by
      positivity, hC₁, by linarith only [hC₆], hγ0, hγ0le.1, ?_⟩
  intro γ hγ hγγ m' η lam cf c2 hη hlam
  have hg : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ.1
  set Φ₀ : ℝ := Kσ * CL * cf * (3 : ℝ) ^ ((1 - γ) * (m' : ℝ)) with hΦ₀
  set S₀ : ℝ := 2 * (Kσ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (γ * (m' : ℝ))) * ((3 : ℝ) ^ m') ^ d with hS₀
  have hS₀pos : 0 < S₀ := by positivity
  set D₀ : ℝ := (4 * lam)⁻¹ * c2 ^ 2 + (3 : ℝ) ^ (((d : ℝ) + 1) * ((m' + 1 : ℤ) : ℝ)) *
    (Kσ * Real.sqrt γ * (3 : ℝ) ^ (-(γ * ((m' + 1 : ℤ) : ℝ)))) *
      (CL * (3 : ℝ) ^ (((m' + 1 : ℤ) : ℝ) / 2) * cf) ^ 2 with hD₀
  obtain ⟨k₁, Hk⟩ := exists_lowerBound_threshold (C₁ * D₀)
    (S₀ * ((Real.sqrt A + 1) * (ε₂⁻¹ * Φ₀)) ^ 2)
    (β := 2 * (1 - γ)) (ε := η / 5) (by linarith only [hγ.2]) (by positivity) hΔ0
  refine ⟨max k₀ k₁, le_max_left .., ?_⟩
  intro M hM hR p hp hpc kin n hn y k hk hkmax hkn K hK
  obtain ⟨hhf, -, -, -, -, -, -, hγq, -⟩ := Hγ γ hγ.1 hγγ
  obtain ⟨hh5, Hev⟩ := Hev γ hγ.1 (hγγ.trans hγ0le.2.2.1)
  obtain ⟨hmono, hinv, hup⟩ := Hσ γ hγ.1 (hγγ.trans hγ0le.2.2.2.1) M hM
  have hh5' : (5 : ℝ) ≤ blockLength κ γ := by exact_mod_cast hh5
  have hrange : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.1.le (by linarith only [hh5'])) _
  let e₀ : Vec d := Pi.single ⟨0, by omega⟩ 1
  have he₀ : vecNorm e₀ = 1 := by
    have h := PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) ⟨0, by omega⟩ (1 : ℝ)
    rwa [norm_one] at h
  obtain ⟨G, hG, HG⟩ :=
    Hev M hM hR e₀ he₀ p hp (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hrange)) n
    hn m' y k (by omega) hkmax K hK
  obtain ⟨hk1, hk2⟩ := Hk k (by omega)
  refine ⟨G, hG, fun ω hωG hω f u hf hf2 hu hηu e' he' ↦ ?_⟩
  have hcf0 : 0 ≤ cf := by
    obtain ⟨x, hx⟩ := hf.exists
    exact (abs_nonneg _).trans hx
  -- the energy of the resolvent
  obtain ⟨hint, htot⟩ := resolvent_energy hd hγ _ _ hlam f u hu
  simp only [norm_sq_eq_vecNormSq_ofLp] at hint htot hηu
  set v : Vec d → Vec d := fun x ↦ WithLp.ofLp (u.2 x) with hv
  let g : Vec d → ℝ := fun x ↦ M.nu * vecNormSq (v x)
  have hg₀ (x : Vec d) : 0 ≤ g x := mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have henergy {S Q : Set (Vec d)} (hS : S ⊆ Q) {w : Vec d → Vec d} (h : w =ᵐ[volume.restrict Q] v)
    :
      ∫ x in S, M.nu * vecNormSq (w x) = ∫ x in S, g x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS h] with x hx
    rw [hx]
  have hs0 : 0 ≤ lowS k ∧ lowS k ≤ k := by unfold lowS; omega
  have hk25' : 25 * (Δ : ℤ) ≤ k := by omega
  have hkb' : 2 * (b : ℤ) + 20 ≤ k := by omega
  -- the discarded energy
  obtain ⟨Ub, Fb, -, hUb, -, hUbw, hFb⟩ := Hloc hγ hω ⟨M.nu, M.nu_pos⟩ hlam hcf0 K f u hu hf
    (latticePt m' y) (m' + 1)
  have hdisc := HG ω hωG Ub Fb hUbw (hFb.trans_lt ENNReal.ofReal_lt_top)
  have hUQ : cube (latticePt m' y) m' ⊆ cube (latticePt m' y) (m' + 1) :=
    TwoLevel.chainA_cube_subset _ (by omega)
  have hbase := (qilowC_interior_base_cells (L := m' - k) (s := m' - lowS k) (m' :=
    m') (by omega) (by omega) y).2
  have hVU (bad : (Fin d → ℤ) → Set (ℤ → ShellField d)) : lowBadRegion (m' - k)
      (lowInteriorRegion (cube (latticePt m' y) m') (m' - lowS k)) bad ω ⊆ cube
        (latticePt m' y) m' :=
    Set.iUnion_subset fun z ↦ Set.iUnion₂_subset fun hz _ ↦ hbase z hz
  rw [henergy (Set.sdiff_subset.trans hUQ) hUb, henergy ((hVU _).trans hUQ) hUb,
    henergy subset_rfl hUb] at hdisc
  have hD₀le : (∫ x in cube (latticePt m' y) (m' + 1), g x) +
    (3 : ℝ) ^ (((d : ℝ) + 1) * ((m' + 1 : ℤ) : ℝ)) *
      (sigmaBar M (m' + 1))⁻¹ * (holderHalfSeminorm (cube (latticePt m' y) (m' + 1)) Fb).toReal ^
        2 ≤ D₀ := by
    refine add_le_add ((htot _).trans ?_) ?_
    · gcongr
    · have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hFb
      have h2 := hinv (m' + 1)
      have h3 : 0 < sigmaBar M (m' + 1) := (Annealed.sigmaBar M _).2
      gcongr
  have hdisc' :=
    hdisc.trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD₀le (zero_le_one.trans hC₁))
    (by positivity)).trans (hk1.trans
      (show η / 5 ≤ 1 / 5 * ∫ x in cube (latticePt m' y) m', g x by linarith only [hηu])))
  -- a scale with many good cells
  have hT : 0 < lowT Δ k := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := le_mul_lowT hΔ hk25'
    rw [h0, Nat.cast_zero, mul_zero] at this
    omega
  have hle (t : Fin (lowT Δ k)) : lowScale (m' - k) 0 Δ (t.val + 1) + 2 + b ≤ m' - lowS k := by
    refine le_trans ?_ (lowScale_top_le hΔ0 (m' := m') hkb')
    have : ((t.val + 1 : ℕ) : ℤ) * Δ ≤ (lowT Δ k : ℤ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast t.2) (by positivity)
    unfold lowScale
    linarith only [this]
  obtain ⟨t, Gs, hGs, hE⟩ := qilowC_select_energy_scale ω y hT (by omega) (by omega)
    (fun t ↦ by have := hle t; omega) _ g hg₀ hint.integrableOn hdisc'
  have hlt := hle t
  have hlL : m' - k + Δ ≤ lowScale (m' - k) 0 Δ (t.val + 1) := by
    have : (0 : ℤ) ≤ (t.val : ℤ) * Δ := by positivity
    unfold lowScale
    push_cast
    linarith only [this]
  generalize lowScale (m' - k) 0 Δ (t.val + 1) = l at hGs hE hlt hlL
  have hkin : 12 ≤ kin := by
    have := mul_le_mul_of_nonneg_right (le_max_left 2 ⌈C₆ * p / (blockLength κ γ : ℝ)⌉)
      (by omega : (0 : ℤ) ≤ blockLength κ γ)
    simp only [kin]
    linarith only [this, hh5]
  have hn5 : n + 5 ≤ l := by omega
  -- the sizes of the diffusivity and of the load
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hσU : sigmaBar M (l + 2) * ((3 : ℝ) ^ m') ^ d ≤ S₀ := by
    have h1 := hup (n + 2) m' (by omega)
      (hn.trans ((div_le_one (by linarith only [hh5'])).2 (by linarith only [hh5'])))
    exact mul_le_mul_of_nonneg_right ((hmono (l + 2) m' (by omega)).trans
      (mul_le_mul_of_nonneg_left h1 zero_le_two)) (by positivity)
  set Φ : ℝ := Φ₀ * (3 : ℝ) ^ (-((1 - γ) * (lowS k : ℝ))) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  set Ξ : ℝ := Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η with hΞ
  have hΞ0 : 0 ≤ Ξ := by positivity
  have hρ : (2 * Kσ)⁻¹ * Ξ * S₀ = η := by
    have h1 : (3 : ℝ) ^ (-((d + γ) * (m' : ℝ))) * ((3 : ℝ) ^ (γ * (m' : ℝ)) * ((3 : ℝ) ^ m') ^ d) =
      1 := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos,
        ← Real.rpow_add three_pos]
      convert Real.rpow_zero (3 : ℝ) using 2
      ring
    calc _ = (2 * Kσ)⁻¹ * (2 * Kσ) * (Real.sqrt γ * (Real.sqrt γ)⁻¹) *
           ((3 : ℝ) ^ (-((d + γ) * (m' : ℝ))) *
          ((3 : ℝ) ^ (γ * (m' : ℝ)) * ((3 : ℝ) ^ m') ^ d)) * η := by rw [hΞ, hS₀]; ring
      _ = η := by
        rw [h1, inv_mul_cancel₀ (by positivity), mul_inv_cancel₀ hg.ne', one_mul, one_mul, one_mul]
  have hY : (2 * Kσ)⁻¹ * Ξ * (sigmaBar M (l + 2) * ((3 : ℝ) ^ m') ^ d) ≤
    ∫ x in cube (latticePt m' y) m', g x :=
    ((mul_le_mul_of_nonneg_left hσU (by positivity)).trans_eq hρ).trans hηu
  have hload : sigmaBar M (l + 2) * ((3 : ℝ) ^ m') ^ d * ((Real.sqrt A + 1) * (ε₂⁻¹ * Φ)) ^ 2 ≤
      ∫ x in cube (latticePt m' y) m', g x := by
    refine (mul_le_mul_of_nonneg_right hσU (sq_nonneg _)).trans (le_trans (le_of_eq ?_)
      (hk2.trans ((by linarith only [hη] : η / 5 ≤ η).trans hηu)))
    have h1 : (3 : ℝ) ^ (-(2 * (1 - γ) * (lowS k : ℝ))) =
      ((3 : ℝ) ^ (-((1 - γ) * (lowS k : ℝ)))) ^ 2 := by
      rw [← Real.rpow_mul_natCast zero_le_three]
      push_cast
      ring_nf
    rw [h1, hΦ]
    ring
  have hbudget := (cell_budget_le hD1 hCδ hCf hq0 hq1 hε₁ hε₁D hε₂D hγq).trans hq2
  -- the numbers of the good cells
  have hS := loadedCells_moment (n := n) (L := l + 2 + b) (k := b + 2) (by omega) (by omega)
    (by push_cast; ring) y
    hg₀ hint.integrableOn (fun z ↦ vecNorm (volumeAverageVec (cube (latticePt n z) n) v) ^ p)
    (fun z ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)
    (structureFn M e₀ p (l + 2) n (by omega)) hB hCc hA hε₁B
    ⟨hε₂.1, hε₂.2.trans (by norm_num)⟩ hΦ0 hp hcw.le (hσ _) (by positivity) Gs
    (fun j hj ↦ subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior
      (cube_ne_univ m' y) (by omega) (hGs j hj).1)) hE hY hload fun j hj ↦ by
    obtain ⟨Uj, Fj, -, hUj, hFjm, hUjw, hFj⟩ :=
      Hloc hγ hω ⟨M.nu, M.nu_pos⟩ hlam hcf0 K f u hu hf (latticePt l j) (l + 2 + b)
    obtain ⟨r, Mq, hr, hMq, h1, h2, h3⟩ := Hcell M hM (hγγ.trans hγ0le.2.1) hhf ω e₀ hp j
      (by omega) hn5 hcw
      (by linarith only [hK2]) (by linarith only [hCδ]) hε₂.1 hε₂m hA0.le hbudget
        (hmono _ _ (by omega)) (hGs j hj).2 Uj
      Fj Φ hΦ0 hFjm hUjw fun r hr x hx ↦
        cell_load_size_le hγ hKσ hCL hcf0 (by omega) hσ hinv hFj (Finset.mem_Icc.1 hr).2 hx
    have hsub : cube (latticePt l j) l ⊆ cube (latticePt l j) (l + 2 + b) :=
      TwoLevel.chainA_cube_subset _ (by omega)
    rw [henergy hsub hUj] at h1
    rw [henergy subset_rfl hUj] at h2
    refine ⟨r, Mq, hr, hMq, h1, h2, fun hA' hΦ' ↦ (h3 hA' hΦ').trans_eq (congrArg ENNReal.ofReal
      (congrArg (cellAvg _) (funext fun z ↦ ?_)))⟩
    rw [lowCells_avgVec_congr (ae_restrict_of_ae_restrict_of_subset
      ((qilowC_aligned_subcell (by omega) z.2).trans hsub) hUj)]
  -- the scale and the direction
  have hcomp : structureFn M e' p (m' - k + 2) n hkn ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2) * (2 * CS ^ p)) * structureFn M e₀ p (l + 2) n
        (by omega) := by
    have h1 := (exconv_frob M hR he₀ he' hp hkn).1.trans (exconv_frob M hR he₀ he' hp hkn).2
    have h2 :=
      (HS (min cflat₀ cS) ⟨lt_min hcf hcS.1, min_le_right ..⟩ γ p ⟨hγ.1, hγγ.trans hγ0le.2.2.2.2,
      hp, hpc⟩ M hM
      hR n hn e₀ he₀).2.2 (m' - k + 2) (l + 2) hkn (by omega)
    refine h1.trans ((mul_le_mul' le_rfl h2).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    ring
  refine (mul_le_mul' le_rfl hcomp).trans (le_trans ?_ hS)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (lower_constant_le hp hcw hc₁ (by positivity) (by linarith only [hCS]) hΞ0 (by omega))) le_rfl

end ScalarMultifractal.Forced
