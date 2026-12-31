module

public import ScalarMultifractal.Forced.Recursion.Load
public import ScalarMultifractal.Forced.Recursion.Shells
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Forced.Comparison.Cutoff
import ScalarMultifractal.WeightedRecursion.Main

/-! # The contraction on a good cell, with a source (Proposition 13.6(c))

Source: `sections/14-forced.tex:249-253`. On a good cell `I' = x + □_l` of the root cell
`z + □_{-2}`, `V = x + □_L` with `L = l + 2 + b`, Lemma 13.7 and the conditions (ii)-(iv) give, for
the viscous resolvent with the shells up to `K`, `⨍_{Q ⊆ I'} y_Q^q ≤ ρ' (1 + C_Ξ 3^{qL} κ̄^{2q})
y_V^q + A₀ 3^{qL} (1 + κ̄^{2q})`, `ρ' = 6 C_cmp C_loc e^{-ϖ}`. Condition (ii) is for every top, so
no limit of the errors (e.fo.lsc) is used. The constants do not depend on `K`, `ν` and `λ`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open IntermittentField LagrangianIntermittency QuenchedIntermittency
open ScalarMultifractal.Dimension.Local ScalarMultifractal.WeightedRecursion
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- `y_Q = ⨍_Q ν|∇θ|²`, for the gradient `g = ∇θ`. -/
@[expose] noncomputable def cellDissipation (ν : ℝ)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (Q : Set (Vec d)) : ℝ :=
  volumeAverage Q fun p ↦ ν * vecNormSq (WithLp.ofLp (g p))

/-- `y_Q ≥ 0`. -/
theorem cellDissipation_nonneg {ν : ℝ} (hν : 0 < ν)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) (Q : Set (Vec d))
      : 0 ≤ cellDissipation ν g Q :=
  mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg hν.le (vecNormSq_nonneg _))

/-- The density `ν|∇θ|²` is integrable on `ℝ^d`. -/
theorem integrable_dissipationDensity (ν : ℝ)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) :
    Integrable fun p ↦ ν * vecNormSq (WithLp.ofLp (g p)) := by
  have h (v : EuclideanSpace ℝ (Fin d)) : vecNormSq (WithLp.ofLp v) = ‖v‖ ^ 2 :=
    (vecNorm_sq_eq_vecNormSq _).symm
  simp only [h]
  exact ((Lp.memLp g).integrable_norm_pow two_ne_zero).const_mul ν

/-- `C_Ξ = 3^{d(b+2)q} e^ϖ d³`. -/
@[expose] noncomputable def shellConstant (d b : ℕ) (Λ q : ℝ) : ℝ :=
  (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * Real.exp (decayExponent d Λ q) * d ^ 3

/-- `A₀ = C_cmp (8 d ε₂^{-2q} + 2 + 4 d³)(1 + S ‖f‖_∞²)`. -/
@[expose] noncomputable def sourceConstant (d : ℕ) (Ccmp ε₂ q S c : ℝ) : ℝ :=
  Ccmp * (8 * d * ε₂ ^ (-(2 * q)) + 2 + 4 * d ^ 3) * (1 + S * c ^ 2)

theorem shellConstant_nonneg (d b : ℕ) (Λ q : ℝ) : 0 ≤ shellConstant d b Λ q := by
  unfold shellConstant
  positivity

theorem sourceConstant_nonneg (d : ℕ) {Ccmp ε₂ q S c : ℝ} (hC : 0 ≤ Ccmp) (hε : 0 ≤ ε₂)
    (hS : 0 ≤ S) :
    0 ≤ sourceConstant d Ccmp ε₂ q S c := by
  unfold sourceConstant
  positivity

/-- `γ^q Z^{2q} ≤ 4 γ^{q/4} + 4 D₁ t X^{2q}` for `Z ≤ Z⁺ + δ X`, `Z⁺ ≤ γ^{-3/8}`,
`δ^{2q} ≤ D₁ t`. -/
private theorem shell_power_le {g Z Zp δ X q D₁ t : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ Zp + δ * X)
    (hZp0 : 0 ≤ Zp) (hZp : Zp ≤ g ^ (-(3 / 8) : ℝ)) (hδ : 0 ≤ δ) (hX : 0 ≤ X)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hδt : δ ^ (2 * q) ≤ D₁ * t) :
    g ^ q * Z ^ (2 * q) ≤ 4 * g ^ (q / 4) + 4 * (D₁ * t * X ^ (2 * q)) := by
  have h2q : 0 ≤ 2 * q := by linarith only [hq.1]
  have hδX : 0 ≤ δ * X := mul_nonneg hδ hX
  have hgq : 0 < g ^ q := Real.rpow_pos_of_pos hg q
  have h₁ : Z ^ (2 * q) ≤ 4 * (Zp ^ (2 * q) + (δ * X) ^ (2 * q)) := by
    have hm0 : 0 ≤ max Zp (δ * X) := hZp0.trans (le_max_left _ _)
    have hm : Z ≤ 2 * max Zp (δ * X) := by
      linarith only [hZ, le_max_left Zp (δ * X), le_max_right Zp (δ * X)]
    refine (Real.rpow_le_rpow hZ0 hm h2q).trans ?_
    rw [Real.mul_rpow zero_le_two hm0]
    have h4 : (2 : ℝ) ^ (2 * q) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith only [hq.2] : 2 * q ≤ 2)).trans_eq (by norm_num)
    refine mul_le_mul h4 ?_ (by positivity) (by norm_num)
    have ha := Real.rpow_nonneg hZp0 (2 * q)
    have hb := Real.rpow_nonneg hδX (2 * q)
    rcases max_choice Zp (δ * X) with h | h <;> rw [h] <;> linarith only [ha, hb]
  have h₂ : g ^ q * Zp ^ (2 * q) ≤ g ^ (q / 4) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZp0 hZp h2q) hgq.le).trans_eq ?_
    rw [← Real.rpow_mul hg.le, ← Real.rpow_add hg]
    ring_nf
  have h₃ : g ^ q * (δ * X) ^ (2 * q) ≤ D₁ * t * X ^ (2 * q) := by
    refine (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hg.le hg1 hq.1.le)).trans ?_
    rw [Real.mul_rpow hδ hX]
    exact mul_le_mul_of_nonneg_right hδt (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ hgq.le
  linarith only [h₂, h₃, h₄]

/-- The two brackets of (e.fo.cmp) under the conditions of a good cell: `W = γ^q Z^{2q}`,
`h = ε₂^{-2q}`, `x = κ̄^{2q}`, `t = 3^{qL}`. -/
private theorem bracket_arith {C c T s e E F h D D₁ W G x t S Y P : ℝ} (hC : 0 ≤ C) (hc : 1 ≤ c)
    (hE : 0 ≤ E)
    (hE1 : E ≤ 1) (hEF : E * F = 1) (hT : T ≤ 3 * c * E) (hs : s ≤ E) (he : e ≤ E) (hh : 0 ≤ h)
    (hD : 1 ≤ D)
    (hD₁ : 0 ≤ D₁) (hG0 : 0 ≤ G) (hG : 4 * (D * G) ≤ E) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hW : W ≤ 4 * G + 4 * (D₁ * t * x)) (hY : 0 ≤ Y) (hP0 : 0 ≤ P) (hP : P ≤ (1 + S) * t) :
    C * (T + s + e + D * W) * Y + C * (h * (T + s) + 1 + W) * P ≤
      6 * C * c * E * (1 + D * F * D₁ * t * x) * Y + C * (4 * c * h + 2 + 4 * D₁) * (1 + S) *
        (1 + x) * t := by
  have hcE : E ≤ c * E := le_mul_of_one_le_left hE hc
  have hDt : 0 ≤ D * (D₁ * t * x) := by positivity
  have h₁ : T + s + e + D * W ≤ 6 * c * E * (1 + D * F * D₁ * t * x) := by
    have a := mul_le_mul_of_nonneg_left hW (zero_le_one.trans hD)
    have b : 6 * c * E * (D * F * D₁ * t * x) = 6 * c * (D * (D₁ * t * x)) := by
      linear_combination 6 * c * D * D₁ * t * x * hEF
    have b' : D * (D₁ * t * x) ≤ c * (D * (D₁ * t * x)) := le_mul_of_one_le_left hDt hc
    linarith only [a, b, b', hcE, hT, hs, he, hG, hDt]
  have h₂ : h * (T + s) + 1 + W ≤ (4 * c * h + 2 + 4 * D₁) * (1 + x) := by
    have a : T + s ≤ 4 * c := by
      have := mul_le_mul_of_nonneg_left hE1 (zero_le_one.trans hc)
      linarith only [hT, hs, hcE, this]
    have a' := mul_le_mul_of_nonneg_left a hh
    have b : 4 * G ≤ 1 := by
      have := le_mul_of_one_le_left hG0 hD
      linarith only [this, hG, hE1]
    have b' : D₁ * t * x ≤ D₁ * x :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD₁ ht1) hx
    have e₁ : 0 ≤ (4 * c * h + 2) * x := by positivity
    linarith only [hW, a', b, b', e₁, hD₁]
  refine add_le_add ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC) hY).trans_eq (by
    ring)) ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hC) hP hP0 (by positivity)).trans_eq (by ring)

/-- `δ^{2q} ≤ d³ 3^{q(l+2+b)}` for `δ = d^{3/2} 3^{(1-γ)(l+2)}`, `l + 2 ≤ 0`. -/
private theorem far_weight_le [NeZero d] {γ q : ℝ} (hγ : γ ≤ 1 / 32) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {l : ℤ}
    (hl : l + 2 ≤ 0) (b : ℕ) :
    ((d : ℝ) ^ (3 / 2 : ℝ) * (3 : ℝ) ^ ((1 - γ) * ((l + 2 : ℤ) : ℝ))) ^ (2 * q) ≤
      d ^ 3 * (3 : ℝ) ^ (q * ((l + 2 + b : ℤ) : ℝ)) := by
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 NeZero.one_le
  have hl' : ((l + 2 : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.2 hl
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul three_pos.le]
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
    (by positivity)
  · rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hd ?_
    push_cast
    linarith only [hq.2]
  · have h₁ :=
      mul_nonneg hq.1.le
      (mul_nonneg_of_nonpos_of_nonpos hl' (by linarith only [hγ] : 2 * γ - 1 ≤ 0))
    have h₂ : (0 : ℝ) ≤ q * b := mul_nonneg hq.1.le b.cast_nonneg
    rw [Int.cast_add (l + 2), Int.cast_natCast]
    linarith only [h₁, h₂]

/-- `Ψ^q ≤ (1 + A) 3^{qL}` for `Ψ ≤ A 3^L`. -/
private theorem load_rpow_le {Ψ A q : ℝ} (hΨ : 0 ≤ Ψ) (hA : 0 ≤ A) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {L : ℤ}
    (h : Ψ ≤ A * (3 : ℝ) ^ (L : ℝ)) : Ψ ^ q ≤ (1 + A) * (3 : ℝ) ^ (q * (L : ℝ)) := by
  refine (Real.rpow_le_rpow hΨ h hq.1.le).trans ?_
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul three_pos.le, mul_comm (L : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Real.rpow_le_rpow hA (by linarith only : A ≤ 1 + A) hq.1.le).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hA]) hq.2.le).trans_eq
    (Real.rpow_one _)

/-- **The contraction on a good cell with a source**, for the shells up to `K`, uniformly in
`K ≥ 0`. -/
theorem goodCell_source_contraction (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ (k : ℕ) (εs Cexc Ccmp S γ₀ : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧ 1 ≤ Ccmp ∧
      0 ≤ S ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε₂ q Λ : ℝ), k + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs → Cexc * b * ε₂ ≤ 1 →
      q ∈ Set.Ioo 0 1 → 0 ≤ Λ →
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-decayExponent d Λ q) →
      ε₂ ^ (2 * q) ≤ Real.exp (-decayExponent d Λ q) →
      4 * ((3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ (q / 4)) ≤ Real.exp (-decayExponent d Λ q) →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (K : ℤ), 0 ≤ K → ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ ⟨truncateShells K ω, truncateShells_mem_omegaReg K hω⟩ ⟨M.nu,
      M.nu_pos⟩ lam f u →
    (∀ᵐ x, |f x| ≤ c) → ∀ (i v : Fin d → ℤ) (Mdep : ℕ) {n l : ℤ}, l + 2 + b ≤ -2 → n ≤ l →
    molecularRatio M.nu γ cstar n ≤ 1 → latticePt l v ∈ cube (latticePt (-2) i) (-2) →
    HasSmallErrors M ε₂ b l v ω → HasSmallUpperShells γ l v ω → HasSmallBottom M q Λ Mdep l v ω →
    let t : ℝ := (3 : ℝ) ^ (q * ((l + 2 + b : ℤ) : ℝ))
    let x : ℝ := windowShellSum γ K (rootWindow i) ω ^ (2 * q)
    (cellAvg (cellIndex d (l - Mdep) l) fun y ↦
        cellDissipation M.nu u.2 (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) ^ q) ≤
      6 * Ccmp * (2 * d) * Real.exp (-decayExponent d Λ q) * (1 + shellConstant d b Λ q * t * x) *
          cellDissipation M.nu u.2 (cube (latticePt l v) (l + 2 + b)) ^ q +
        sourceConstant d Ccmp ε₂ q S c * (1 + x) * t := by
  obtain ⟨k, εs, Cexc, hk, hεs, hCexc, H⟩ := cutoffComparison d hd
  obtain ⟨Ccmp, γ₁, hCcmp, hγ₁, H⟩ := H hcstar
  obtain ⟨S, γ₂, hS, hγ₂, HF⟩ := viscousResolvent_truncateShells_load d hd hcstar
  refine ⟨k, εs, Cexc, Ccmp, S, min γ₁ γ₂, hk, hεs, hCexc, hCcmp, hS, lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hM hγ0 b ε₂ q Λ hb hε hsmall hq hΛ hP3 hP4 hP7 hγ ω hω lam c hlam hc K hK f u hu hf i v
    Mdep n l hl hnl
    hmol hv herr hsh hbot t x
  have hln : l - Mdep ≤ l := sub_le_self l (Int.natCast_nonneg Mdep)
  obtain ⟨U, F, Φ, hΦ, hUg, hF, hw, hload, hΨ⟩ := HF M hM (hγ0.trans (min_le_right _ _)) hγ hω hlam
    hc K f u hu hf
    (latticePt l v) (r := l + 2) (L := l + 2 + b) (by lia) (by lia) (by lia) hmol
  have ht : LowTopErrors M ω ε₂ b l v := fun r hr m hrm ↦ by
    rw [pathError_eq_cubeError M ∅ ω _ hrm, pathCentre_empty]
    exact herr r hr m hrm
  have h := H M hM (hγ0.trans (min_le_left _ _)) b ε₂ q hb hε hsmall hq ω l K (l - Mdep) hln v
    (by lia) ht U F Φ hΦ hF
    hw fun r hr ↦ hload r (Finset.mem_Icc.1 hr).2
      (TwoLevel.chainA_cube_subset _ (Finset.mem_Icc.1 hr).2)
  have hy {Q : Set (Vec d)} (hQ : Q ⊆ cube (latticePt l v) (l + 2 + b)) :
      (volumeAverage Q fun p ↦ M.nu * vecNormSq (U.grad p)) = cellDissipation M.nu u.2 Q := by
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQ hUg] with p hp
    rw [hp]
  simp only at h
  rw [average_cubeCells_eq_cellAvg v hln fun Q ↦
    (volumeAverage Q fun p ↦ M.nu * vecNormSq (U.grad p)) ^ q,
    hy subset_rfl] at h
  have hcells (y : cellIndex d (l - Mdep) l) :
      (volumeAverage (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) fun p ↦
        M.nu * vecNormSq (U.grad p)) =
        cellDissipation M.nu u.2 (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) :=
    hy (((cube_cellPartition hln (latticePt l v)).2.1 y.1 y.2).trans
      (TwoLevel.chainA_cube_subset _ (by lia)))
  simp only [hcells] at h
  refine h.trans ?_
  have hd1 : (1 : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.2 hd
    linarith only [this]
  have hW := shell_power_le hγ.1 (by linarith only [hγ.2]) (shellFieldSize_nonneg _ _ _ _)
    (shellFieldSize_le γ (by lia) hK hv ω) (upperShellSize_nonneg _ _ _ _) hsh (by positivity)
    (windowShellSum_nonneg _ _ _ _) hq (far_weight_le hγ.2 hq (by lia) b)
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hy0 : 0 ≤ cellDissipation M.nu u.2 (cube (latticePt l v) (l + 2 + b)) :=
    cellDissipation_nonneg M.nu_pos _ _
  have hx0 : 0 ≤ x := Real.rpow_nonneg (windowShellSum_nonneg _ _ _ _) _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos hq.1.le (Int.cast_nonpos.2 (by lia)))
  have hfin := bracket_arith (C := Ccmp) (c := 2 * d) (h := ε₂ ^ (-(2 * q)))
    (D := (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q)) (F := Real.exp (decayExponent d Λ q))
    (zero_le_one.trans hCcmp) hd1
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (decayExponent_nonneg d hΛ hq)))
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]) hbot hP3 hP4
    (Real.rpow_nonneg hε.1.le _)
    (Real.one_le_rpow (by norm_num) (mul_nonneg (by positivity) hq.1.le)) (D₁ := d ^ 3)
    (by positivity)
    (Real.rpow_nonneg hγ.1.le _) hP7 hx0 (by positivity) ht1 hW (Real.rpow_nonneg hy0 q)
    (Real.rpow_nonneg (by positivity) q) (load_rpow_le (by positivity) (by positivity) hq hΨ)
  refine le_of_eq_of_le ?_ (hfin.trans_eq ?_)
  · simp only [mul_assoc]
  · simp only [shellConstant, sourceConstant, t, x]
    ring

end ScalarMultifractal.Forced
