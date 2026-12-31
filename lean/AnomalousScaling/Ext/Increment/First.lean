module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Ext.Increment.Short
import AnomalousScaling.Ext.Increment.FirstBounds
import AnomalousScaling.Ext.Increment.FirstMoments
import AnomalousScaling.Ext.Increment.FirstResidual
import AnomalousScaling.Ext.Increment.RigidMotion
import AnomalousScaling.Frozen.haar_stationarity
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.first_scales
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Block.Defect3.CellDefect
import AnomalousScaling.Block.Defect12.Pathwise
import AnomalousScaling.Block.Start.Cells
import AnomalousScaling.Block.Start.Defect
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Proof.Recurrence.Cells

/-!
# The first scales of the increment profile

AZ, Lemma 14.16, lines 178–204.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

open Block Proof

private theorem inc_measurable_at_cell {d : ℕ} (hd : 2 ≤ d) (M : ABKModel d)
    [NeZero d] (hR : IsRotationInvariant M) {n m : ℤ} (hm : n + 2 ≤ m)
    {z y : Fin d → ℤ} (hy : y - z ∈ cellIndex d n (m - 2))
    (ϑ : cube (0 : Vec d) 0) {r : ℝ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1))
    {e' : Vec d} (he' : vecNorm e' = 1) :
    AEMeasurable (incrementVector M.nu_pos n m hm z y hy ϑ r hr e' he') M.P.toMeasure := by
  let j : cellIndex d n (m - 2) := ⟨y - z, hy⟩
  have h := (increment_family_stationary hd M hR hm z ϑ hr he').1
  have h' := (measurable_pi_apply j).comp_aemeasurable h
  have he : z + j.1 = y := by dsimp [j]; abel
  convert h' using 1
  funext ω
  simp only [Function.comp_apply]
  unfold incrementVector
  rw [he]

private theorem inc_lift_euclidean {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Vec d} (hX : AEMeasurable X μ) :
    AEStronglyMeasurable (fun ω ↦ (WithLp.toLp 2 (X ω) : EuclideanSpace ℝ (Fin d))) μ :=
  ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).measurable.comp_aemeasurable hX).aestronglyMeasurable

/-- AZ Lemma 14.16: in the range, for every shift, (a) for `L₀ ≤ l ≤ L₀ + J₀h`,
`0 < 𝒟(l) < ∞` and `|log 𝒟(l) − log 𝒮_p(l)| ≤ Cp√γ` (with `0 < 𝒮_p(l) < ∞`); hence `𝒟`
satisfies the conclusion of Proposition 3.9, `|log 𝒟(L₀)| ≤ Cp√γ` and `𝒟(L₀) ≥ 1/2`;
(b) for `V = 3^n z + □_{L₀+g}`, `1 ≤ g ≤ J₀h`, `y = 3^n z' ∈ 3^nℤ^d ∩ I_V`, `W = y + □_{L₀}` and
`T_y = T_{V,g}(y + □_n)`: `|𝐡_{W,y}|^{4p}` is integrable with `E|𝐡_{W,y}|^{4p} ≤ C`, and
`‖ |𝐡_{V,y} − (I + T_y)^t 𝐡_{W,y}| ‖_{L^q} ≤ C √(qγ)` for `q ∈ [1, 8p]`. -/
theorem inc_first (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    ∀ (e e' : Vec d), Book.Ch02.vecNorm e = 1 → ∀ he' : Book.Ch02.vecNorm e' = 1,
    ∀ ϑ : cube (0 : Vec d) 0,
    let D := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    let D₀ := D ⟨n + 2, le_rfl⟩
    -- (a)
    ((∀ l : {l : ℤ // n + 2 ≤ l}, l.1 ≤ n + 2 + J₀ * blockLength κ γ →
        let S := structureFunction M n e e' p l.1
        0 < D l ∧ D l < ⊤ ∧ 0 < S ∧ S < ⊤ ∧
        |Real.log (D l).toReal - Real.log S.toReal| ≤ C * p * Real.sqrt γ) ∧
      (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
        let Dg := D ⟨n + 2 + g, by omega⟩
        0 < Dg ∧ Dg < ⊤ ∧
        |Real.log (Dg.toReal / D₀.toReal) - growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤
          C * p * Real.sqrt γ) ∧
      |Real.log D₀.toReal| ≤ C * p * Real.sqrt γ ∧ ENNReal.ofReal (1 / 2) ≤ D₀) ∧
    -- (b)
    ∀ (z : Fin d → ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (n + 2 + g - 2)),
      let H₀ := incrementVector M.nu_pos n (n + 2) le_rfl z' z' (by
        rw [sub_self]
        apply mem_openCubeSet_originCube_iff.mpr
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_zero]
        have hscale : 0 < (3 : ℝ) ^ (n + 2 - 2) := by positivity
        constructor <;> linarith) ϑ r hr e' he'
      let F := fun ω ↦ Book.Ch02.vecNorm (H₀ ω) ^ (4 * p)
      Integrable F M.P.toMeasure ∧ (∫ ω, F ω ∂M.P.toMeasure) ≤ C ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 8 * p →
        eLpNorm (fun ω ↦ Book.Ch02.vecNorm
          (incrementVector M.nu_pos n (n + 2 + g) (by omega) z z' hz ϑ r hr e' he' ω -
            matVecMul (matTranspose (1 + freshMatrix M (latticePt n z) (n + 2 + g) g
              (cube (latticePt n z') n)
              (subcube_subset_cube (n := n) (k := n + 2) (k' := n) (l := n + 2 + g)
                (by omega) (by omega) ⟨fun i ↦ by simp, hz⟩) ω)) (H₀ ω)))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Js, hs⟩ := inc_short d hd cstar hcstar κ hκ
  obtain ⟨Jf, hf⟩ := first_scales d hd cstar hcstar κ hκ
  obtain ⟨Jt, ht⟩ := fresh_field d hd cstar hcstar κ hκ
  obtain ⟨γi, Ci, hγi, hγimax, hCi, hi⟩ := (inner_smallest_scale d hd cstar hcstar).2
  refine ⟨max (max Js Jf) Jt, ?_⟩
  intro J j J₀ hJ hj hJ₀
  obtain ⟨Cs, cs, hCs, hcs, _, hs⟩ := hs J j J₀
    ((le_max_left _ _).trans ((le_max_left _ _).trans hJ)) hj hJ₀
  obtain ⟨Cf, cf, hCf, hcf, _, hf⟩ := hf J j J₀
    ((le_max_right _ _).trans ((le_max_left _ _).trans hJ)) hj hJ₀
  obtain ⟨Ct, ct, hCt, hct, hctmax, ht⟩ := ht J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀
  obtain ⟨Cd, cd, hCd, hcd, _, hd'⟩ := blk_exists_cell_defect d hd cstar hcstar κ hκ J₀
  obtain ⟨γs, hγs, _, hs⟩ := hs cs hcs le_rfl
  obtain ⟨γf, hγf, _, hf⟩ := hf cf hcf le_rfl
  obtain ⟨γt, hγt, _, ht⟩ := ht ct hct le_rfl
  obtain ⟨γd, hγd, _, hd'⟩ := hd' cd hcd le_rfl
  have hCi0 := zero_lt_one.trans_le hCi
  have hCs0 := zero_lt_one.trans_le hCs
  have hCf0 := zero_lt_one.trans_le hCf
  have hCt0 := zero_lt_one.trans_le hCt
  let A := Real.exp (Real.log 3 * (4 * J₀) + 4 * (Ci + Cf))
  let D := 4 * Real.exp 1 * Real.sqrt (1 + A) * Cs
  let L := 8 + 4 * (Ci + Cf) + 2 * D + 16 * Real.exp 1 * Cs
  let B := Real.exp (8 * Ci)
  let W := 1 + 8 * Ct * Real.sqrt J₀
  let C := 1 + Ci + Cf + 4 * D + B + 16 * Real.exp 1 * Real.sqrt (1 + B) * Cs + Cs + Cd + 2 * W * Cs
  have hA : 0 < A := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hB : 0 < B := Real.exp_pos _
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let c₀ := min (min (cs / 4) (cf / 2)) (min (min ct cd) (1 / (8 * L)))
  have hc₀ : 0 < c₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min hct hcd) (by positivity))
  have hc₀max : c₀ ≤ 1 :=
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans hctmax
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hCi0, hCf0, hD, hB, hCs0, hCd, mul_nonneg hW hCs0.le,
      show 0 ≤ 16 * Real.exp 1 * Real.sqrt (1 + B) * Cs by positivity]
  refine ⟨C, c₀, hC, hc₀, hc₀max, ?_⟩
  intro c hc hcc
  let γ₀ := min γi (min (min γs γf) (min γt γd))
  have hγ₀max : γ₀ ≤ 1 / 256 := (min_le_left _ _).trans hγimax
  refine ⟨γ₀, lt_min hγi (lt_min (lt_min hγs hγf) (lt_min hγt hγd)), hγ₀max, ?_⟩
  intro γ p hp M hM hR r n hr e e' he he'
  have hγ : 0 < γ := hp.1
  have hγmax : γ ≤ 1 / 256 := hp.2.1.trans hγ₀max
  have hp2 : 2 ≤ p := hp.2.2.1
  have hp0 : 0 < p := by linarith only [hp2]
  obtain ⟨hcast, h4, hph, _, _, _⟩ :=
    recurrence_blockLength_range hκ.1 hc (hcc.trans hc₀max) hγ₀max hp
  have hph1 : (1 : ℝ) ≤ (blockLength κ γ).toNat := by
    exact_mod_cast (show 1 ≤ (blockLength κ γ).toNat by omega)
  have hpc : p * Real.sqrt γ ≤ c := by
    apply (sq_le_sq₀ (by positivity) hc.le).1
    rw [mul_pow, Real.sq_sqrt hγ.le]
    exact (le_mul_of_one_le_right (by positivity) hph1).trans hph
  have hpcs : 4 * c ≤ cs := by
    have := hcc.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [this]
  have hpcf : 2 * c ≤ cf := by
    have := hcc.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [this]
  have hpct : c ≤ ct := hcc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hpcd : c ≤ cd := hcc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hsmall : L * (p * Real.sqrt γ) ≤ 1 / 8 := by
    have hh := hcc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have ht := mul_le_mul_of_nonneg_left (hpc.trans hh) hL.le
    rwa [show L * (1 / (8 * L)) = 1 / 8 by field_simp] at ht
  have hsm (K : ℝ) (hK : K ≤ L) : K * (p * Real.sqrt γ) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right hK (by positivity)).trans hsmall
  have hp8 : 8 * p ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hγ)]
    have hh := hsm 8 (by
      dsimp only [L]
      linarith only [hCi0, hCf0, hD, mul_nonneg (Real.exp_nonneg 1) hCs0.le])
    linarith only [hh]
  have hrange (a k δ : ℝ) (hδ : γ₀ ≤ δ) (hk : 1 ≤ k) (ha : k * c ≤ a) :
      (γ, k * p) ∈ admissibleRange κ a δ := by
    refine ⟨hγ, hp.2.1.trans hδ, (le_mul_of_one_le_left hp0.le hk).trans' hp2, ?_⟩
    have hn : 0 ≤ (blockLength κ γ : ℝ) := by
      have h : 0 ≤ blockLength κ γ := by rw [← hcast]; exact Int.natCast_nonneg _
      exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left hp.2.2.2 (zero_le_one.trans hk)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (mul_nonneg hγ.le hn) _))
  have hrS := hrange cs 4 γs ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    (by norm_num) hpcs
  have hrF := hrange cf 2 γf ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    (by norm_num) hpcf
  have hrS' : (γ, p) ∈ admissibleRange κ cs γs := ⟨hγ, hrS.2.1, hp2,
    (le_mul_of_one_le_left hp0.le (by norm_num : (1 : ℝ) ≤ 4)).trans hrS.2.2.2⟩
  have hrF' : (γ, p) ∈ admissibleRange κ cf γf := ⟨hγ, hrF.2.1, hp2,
    (le_mul_of_one_le_left hp0.le (by norm_num : (1 : ℝ) ≤ 2)).trans hrF.2.2.2⟩
  have hrT : (γ, p) ∈ admissibleRange κ ct γt := by
    simpa only [one_mul] using hrange ct 1 γt
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) le_rfl (by simpa using hpct)
  have hrD : (γ, p) ∈ admissibleRange κ cd γd := by
    simpa only [one_mul] using hrange cd 1 γd
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl (by simpa using hpcd)
  have hbase := (hi γ hγ (hp.2.1.trans (min_le_left _ _)) M hM hR).2 n e e' he he'
  have hbasep := hbase.2 p hp2 ((by linarith only [hp2] : p ≤ 8 * p).trans hp8)
  have hbase₂ := hbase.2 (2 * p) (by linarith only [hp2])
    ((by linarith only [hp2] : 2 * p ≤ 8 * p).trans hp8)
  have hbase₄ := hbase.2 (4 * p) (by linarith only [hp2])
    ((by linarith only [hp2] : 4 * p ≤ 8 * p).trans hp8)
  have hbase₈ := hbase.2 (8 * p) (by linarith only [hp2]) hp8
  let S := fun q l ↦ structureFunction M n e e' q l
  let s := S p (n + 2)
  have hs0 : 0 < s.toReal := ENNReal.toReal_pos hbasep.1.ne' hbasep.2.1.ne
  have hpJ (g : ℕ) (hg : (g : ℤ) ≤ J₀ * blockLength κ γ) : p ^ 2 * γ * g ≤ J₀ := by
    have hgr : (g : ℝ) ≤ (J₀ : ℝ) * (blockLength κ γ).toNat := by
      rw [← hcast] at hg
      exact_mod_cast hg
    calc
      _ ≤ p ^ 2 * γ * ((J₀ : ℝ) * (blockLength κ γ).toNat) :=
        mul_le_mul_of_nonneg_left hgr (by positivity)
      _ = J₀ * (p ^ 2 * γ * (blockLength κ γ).toNat) := by ring
      _ ≤ J₀ * c ^ 2 := mul_le_mul_of_nonneg_left hph (Nat.cast_nonneg _)
      _ ≤ J₀ := mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hc.le (hcc.trans hc₀max))
  have hε : 2 * (Ci + Cf) * (p * Real.sqrt γ) ≤ 1 / 8 :=
    hsm _ (by dsimp only [L]; nlinarith only [hCi0, hCf0, hD, mul_nonneg (Real.exp_nonneg 1) hCs0.le])
  have hdε : D * (p * Real.sqrt γ) ≤ 1 / 8 :=
    hsm _ (by dsimp only [L]; linarith only [hCi0, hCf0, hD, mul_nonneg (Real.exp_nonneg 1) hCs0.le])
  have hsmallS : 4 * Real.exp 1 * p * (Cs * Real.sqrt γ) ≤ 1 / 2 := by
    have h := hsm (16 * Real.exp 1 * Cs) (by dsimp only [L]; linarith only [hCi0, hCf0, hD])
    nlinarith only [h]
  have hsmallS₄ : 4 * Real.exp 1 * (4 * p) * (Cs * Real.sqrt γ) ≤ 1 / 2 := by
    have h := hsm (16 * Real.exp 1 * Cs) (by dsimp only [L]; linarith only [hCi0, hCf0, hD])
    nlinarith only [h]
  have hErr₁ (q : ℝ) (hq : 0 ≤ q) : Ci * q * Real.sqrt γ ≤ (Ci + Cf) * (q * Real.sqrt γ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCf0.le)
      (mul_nonneg hq (Real.sqrt_nonneg _))
  have hErr₂ (q : ℝ) (hq : 0 ≤ q) : Cf * q * Real.sqrt γ ≤ (Ci + Cf) * (q * Real.sqrt γ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCi0.le)
      (mul_nonneg hq (Real.sqrt_nonneg _))
  have hprof (g : ℕ) (hg : (g : ℤ) ≤ J₀ * blockLength κ γ) :
      0 < S p (n + 2 + g) ∧ S p (n + 2 + g) < ⊤ ∧
      1 - 2 * ((Ci + Cf) * (p * Real.sqrt γ)) ≤ (S p (n + 2 + g)).toReal ∧
      S (2 * p) (n + 2 + g) ≤ ENNReal.ofReal A := by
    have h := hf γ p hrF' M hM hR n e e' he he' g hg
    have hs' := ENNReal.toReal_pos h.1.ne' h.2.1.ne
    have hlo := (inc_profile_bounds hd hcstar ⟨hγ, hγmax⟩ hp2 (hpJ g hg) M.nu_pos hs' hs0
      (hbasep.2.2.trans (hErr₁ p hp0.le)) (n + 2)
      (h.2.2.trans (hErr₂ p hp0.le))).1
    have h₂ := hf γ (2 * p) hrF M hM hR n e e' he he' g hg
    have hs₂ := ENNReal.toReal_pos h₂.1.ne' h₂.2.1.ne
    have hs₀₂ := ENNReal.toReal_pos hbase₂.1.ne' hbase₂.2.1.ne
    have hg₂ : (2 * p) ^ 2 * γ * g ≤ (4 * J₀ : ℕ) := by push_cast; nlinarith only [hpJ g hg]
    have hε₂ : (Ci + Cf) * ((2 * p) * Real.sqrt γ) ≤ 2 * (Ci + Cf) := by
      have hh := hpc.trans (hcc.trans hc₀max)
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * (Ci + Cf) by positivity)]
    have hp₂₀ : 0 ≤ 2 * p := by positivity
    have hhi := (inc_profile_bounds hd hcstar ⟨hγ, hγmax⟩ (by linarith only [hp2] : 2 ≤ 2 * p)
      hg₂ M.nu_pos hs₂ hs₀₂
      (hbase₂.2.2.trans (hErr₁ (2 * p) hp₂₀)) (n + 2)
      (h₂.2.2.trans (hErr₂ (2 * p) hp₂₀))).2
    refine ⟨h.1, h.2.1, hlo, ?_⟩
    change structureFunction M n e e' (2 * p) (n + 2 + g) ≤ _
    rw [← ENNReal.ofReal_toReal h₂.2.1.ne]
    apply ENNReal.ofReal_le_ofReal
    exact hhi.trans (Real.exp_le_exp.mpr (by push_cast; linarith only [hε₂]))
  intro ϑ Dϑ D₀
  have hsϑ := hs γ p hrS' M hM hR r n hr e' he' ϑ
  have hsϑ₄ := hs γ (4 * p) hrS M hM hR r n hr e' he' ϑ
  have hhaar := (haar_stationarity d hd cstar hcstar γ ⟨hγ, hγmax⟩ M hM hR n e e' he he').1
  have hnear (l : {l : ℤ // n + 2 ≤ l}) (hl : l.1 ≤ n + 2 + J₀ * blockLength κ γ) :
      0 < Dϑ l ∧ Dϑ l < ⊤ ∧ 0 < S p l.1 ∧ S p l.1 < ⊤ ∧
      |Real.log (Dϑ l).toReal - Real.log (S p l.1).toReal| ≤ 2 * D * (p * Real.sqrt γ) := by
    let g := (l.1 - (n + 2)).toNat
    have hlg : l.1 = n + 2 + (g : ℤ) := by have := l.2; dsimp [g]; omega
    have hg : (g : ℤ) ≤ J₀ * blockLength κ γ := by omega
    have hpL := hprof g hg
    rw [← hlg] at hpL
    let I := cellIndex d n (l.1 - 2)
    let : Finite I := (finite_cellIndex d n _).to_subtype
    let : Nonempty I := ⟨⟨0, recurrence_zero_mem_cellIndex d _ _⟩⟩
    let Q (i : I) := cellMatrix M.nu_pos l.2 (z := 0) (z' := i.1) (by simpa only [sub_zero] using i.2)
    let H (i : I) := incrementVector M.nu_pos n l.1 l.2 0 i.1 (by simpa only [sub_zero] using i.2)
      ϑ r hr e' he'
    let R (i : I) ω := matVecMul (matTranspose (Q i ω)) e'
    let X (i : I) (ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (R i ω)
    let Y (i : I) (ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (H i ω - R i ω)
    have hR (i : I) : AEMeasurable (R i) M.P.toMeasure :=
      inc_aemeasurable_cell_readout
        ((Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cellMatrix M.nu_pos l.2
          (by simpa only [sub_zero] using i.2) a b).aemeasurable) e'
    have hH (i : I) : AEMeasurable (H i) M.P.toMeasure :=
      inc_measurable_at_cell hd M ‹IsRotationInvariant M› l.2
        (by simpa only [sub_zero] using i.2) ϑ hr he'
    have hY (i : I) q (hq : 2 ≤ q) (hqp : q ≤ 16 * p) :
        eLpNorm (fun ω ↦ ‖Y i ω‖) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal ((Cs * Real.sqrt γ) * Real.sqrt q) := by
      rw [mul_assoc, mul_comm (Real.sqrt γ), ← Real.sqrt_mul (by linarith only [hq] : 0 ≤ q)]
      exact hsϑ 0 l.1 l.2 hl i.1 (by simpa only [sub_zero] using i.2) q (by linarith only [hq]) hqp
    have hpow (i : I) (ω) (t : ℝ) : ‖X i ω + Y i ω‖ ^ t = vecNorm (H i ω) ^ t := by
      change vecNorm (R i ω + (H i ω - R i ω)) ^ t = _
      rw [add_sub_cancel]
    obtain ⟨hD, hS, hdiff⟩ := inc_average_power_defect hp2
      (by positivity : 0 ≤ Cs * Real.sqrt γ) hA.le hsmallS
      (fun i ↦ inc_lift_euclidean (hR i))
      (fun i ↦ inc_lift_euclidean ((hH i).sub (hR i)))
      (by
        change (∫⁻ ω, ENNReal.ofReal (cellAvg I (fun i ↦ vecNorm (R i ω) ^ (2 * p))) ∂M.P.toMeasure) ≤ _
        have hh := hhaar (2 * p) (by linarith only [hp2]) l.1 l.2
        change structureFunction M n e e' (2 * p) l.1 = _ at hh
        exact hh.symm.trans_le hpL.2.2.2)
      hY
    change Integrable (fun ω ↦ cellAvg I (fun i ↦ ‖X i ω + Y i ω‖ ^ p)) M.P.toMeasure at hD
    change |(∫ ω, cellAvg I (fun i ↦ ‖X i ω + Y i ω‖ ^ p) ∂M.P.toMeasure) -
      ∫ ω, cellAvg I (fun i ↦ vecNorm (R i ω) ^ p) ∂M.P.toMeasure| ≤ _ at hdiff
    simp_rw [hpow] at hD hdiff
    let t := ∫ ω, cellAvg I (fun i ↦ vecNorm (H i ω) ^ p) ∂M.P.toMeasure
    have hDval : Dϑ l = ENNReal.ofReal t :=
      (ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ fun ω ↦
        div_nonneg (finsum_nonneg (fun i ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)) (Nat.cast_nonneg _))).symm
    have hSval : S p l.1 = ENNReal.ofReal
        (∫ ω, cellAvg I (fun i ↦ vecNorm (R i ω) ^ p) ∂M.P.toMeasure) :=
      (hhaar p hp2 l.1 l.2).trans
        (ofReal_integral_eq_lintegral_ofReal hS (ae_of_all _ fun ω ↦
          div_nonneg (finsum_nonneg (fun i ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)) (Nat.cast_nonneg _))).symm
    have hSreal := integral_nonneg (μ := M.P.toMeasure)
      (f := fun ω ↦ cellAvg I (fun i ↦ vecNorm (R i ω) ^ p))
      (fun ω ↦ div_nonneg (finsum_nonneg (fun i ↦ Real.rpow_nonneg (vecNorm_nonneg _) _)) (Nat.cast_nonneg _))
    have heq : |t - (S p l.1).toReal| ≤ D * (p * Real.sqrt γ) := by
      rw [hSval, ENNReal.toReal_ofReal hSreal]
      exact hdiff.trans_eq (by dsimp only [D]; ring)
    have hSlo : 1 / 2 ≤ (S p l.1).toReal := by linarith only [hpL.2.2.1, hε]
    have ht : 1 / 2 ≤ t := by linarith only [hpL.2.2.1, hε, hdε, (abs_le.1 heq).1]
    rw [hDval, ENNReal.toReal_ofReal (by linarith only [ht])]
    exact ⟨ENNReal.ofReal_pos.2 (by linarith only [ht]), ENNReal.ofReal_lt_top,
      hpL.1, hpL.2.1, (inc_log_sub_le ht hSlo).trans
        ((mul_le_mul_of_nonneg_left heq (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)⟩
  have hD₀ := hnear ⟨n + 2, le_rfl⟩ (by
    have h : 0 ≤ blockLength κ γ := by rw [← hcast]; exact Int.natCast_nonneg _
    exact le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg J₀) h))
  have hD₀pos : 0 < D₀ := hD₀.1
  have hD₀fin : D₀ < ⊤ := hD₀.2.1
  have hD₀log : |Real.log D₀.toReal - Real.log s.toReal| ≤ 2 * D * (p * Real.sqrt γ) := hD₀.2.2.2.2
  have hlog₀ : |Real.log D₀.toReal| ≤ (Ci + 2 * D) * (p * Real.sqrt γ) := by
    have hh := abs_sub_le (Real.log D₀.toReal) (Real.log s.toReal) 0
    simp only [sub_zero] at hh
    exact hh.trans ((add_le_add hD₀log hbasep.2.2).trans_eq (by ring))
  have hL₀ : ENNReal.ofReal (1 / 2) ≤ D₀ := by
    have h : 1 / 2 ≤ D₀.toReal := by
      have ht := (abs_le.1 hlog₀).1
      have ht' := Real.exp_le_exp.mpr ht
      rw [Real.exp_log (ENNReal.toReal_pos hD₀pos.ne' hD₀fin.ne)] at ht'
      linarith only [ht', Real.add_one_le_exp (-((Ci + 2 * D) * (p * Real.sqrt γ))),
        hsm (Ci + 2 * D) (by dsimp only [L]; nlinarith only [hCi0, hCf0, mul_nonneg (Real.exp_nonneg 1) hCs0.le])]
    rw [← ENNReal.ofReal_toReal hD₀fin.ne]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨⟨?_, ?_, ?_, hL₀⟩, ?_⟩
  · intro l hl
    have h := hnear l hl
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (by
      dsimp only [C]
      nlinarith only [show 0 ≤ (1 + Ci + Cf + 2 * D + B +
        16 * Real.exp 1 * Real.sqrt (1 + B) * Cs + Cs + Cd + 2 * W * Cs) *
          (p * Real.sqrt γ) by positivity])⟩
  · intro g hg Dg
    have hh := hnear ⟨n + 2 + (g : ℤ), by omega⟩ (by
      change n + 2 + (g : ℤ) ≤ n + 2 + J₀ * blockLength κ γ
      omega)
    have hf' := hf γ p hrF' M hM hR n e e' he he' g hg
    refine ⟨hh.1, hh.2.1, ?_⟩
    rw [Real.log_div (ENNReal.toReal_pos hh.1.ne' hh.2.1.ne).ne'
      (ENNReal.toReal_pos hD₀pos.ne' hD₀fin.ne).ne']
    rw [Real.log_div (ENNReal.toReal_pos hf'.1.ne' hf'.2.1.ne).ne' hs0.ne'] at hf'
    have h := (abs_sub _ _).trans (add_le_add hh.2.2.2.2 hD₀.2.2.2.2)
    have heq : Real.log Dg.toReal - Real.log D₀.toReal - growthExponent d p * tau M.nu γ cstar (n + 2) g =
      (Real.log Dg.toReal - Real.log (S p (n + 2 + g)).toReal -
        (Real.log D₀.toReal - Real.log s.toReal)) +
      (Real.log (S p (n + 2 + g)).toReal - Real.log s.toReal -
        growthExponent d p * tau M.nu γ cstar (n + 2) g) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ((add_le_add h hf'.2.2).trans ?_)
    dsimp only [C]
    nlinarith only [show 0 ≤ (1 + Ci + B + 16 * Real.exp 1 * Real.sqrt (1 + B) * Cs +
      Cs + Cd + 2 * W * Cs) * (p * Real.sqrt γ) by positivity]
  · exact hlog₀.trans (by
      dsimp only [C]
      nlinarith only [show 0 ≤ (1 + Cf + 2 * D + B + 16 * Real.exp 1 * Real.sqrt (1 + B) * Cs +
        Cs + Cd + 2 * W * Cs) * (p * Real.sqrt γ) by positivity])
  ·
    intro z g hg hgg z' hz H₀ F
    let m := n + 2 + (g : ℤ)
    have hm : n + 2 ≤ m := by dsimp [m]; omega
    have hm' : n + 3 ≤ m := by dsimp [m]; omega
    have hz₀ : z' - z' ∈ cellIndex d n (n + 2 - 2) := by
      rw [sub_self]
      exact recurrence_zero_mem_cellIndex d _ _
    have hl₀ : n + 2 ≤ n + 2 + J₀ * blockLength κ γ := by
      rw [← hcast]
      have := mul_nonneg (Int.natCast_nonneg J₀) (Int.natCast_nonneg (blockLength κ γ).toNat)
      omega
    let Q₀ := innerMatrix M.nu_pos (n + 2) (latticePt n z')
    let R₀ := fun ω ↦ matVecMul (matTranspose (Q₀ ω)) e'
    let hV := (blk_cell_geometry hm' hz).2
    let T := freshMatrix M (latticePt n z) m g (cube (latticePt n z') n) hV
    let H := incrementVector M.nu_pos n m hm z z' hz ϑ r hr e' he'
    let Q := cellMatrix M.nu_pos hm hz
    have hm₀ : AEMeasurable H₀ M.P.toMeasure :=
      inc_measurable_at_cell hd M hR le_rfl hz₀ ϑ hr he'
    have hmH : AEMeasurable H M.P.toMeasure :=
      inc_measurable_at_cell hd M hR hm hz ϑ hr he'
    have hmR₀ : AEMeasurable R₀ M.P.toMeasure := inc_aemeasurable_cell_readout
      (Fresh.measurable_innerMatrix _ _ _).aemeasurable e'
    have hQ₀ (ω) : cellMatrix M.nu_pos le_rfl hz₀ ω = Q₀ ω :=
      blk_cellMatrix_child _ _ _ _ _ _
    have h₀ (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 16 * (4 * p)) :
        eLpNorm (fun ω ↦ vecNorm (H₀ ω - R₀ ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (Cs * Real.sqrt (q * γ)) := by
      have hh := hsϑ₄ z' (n + 2) le_rfl hl₀ z' hz₀ q hq hqp
      simpa only [hQ₀, R₀, H₀] using hh
    let X (ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (R₀ ω)
    let Y (ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (H₀ ω - R₀ ω)
    have hbasey₄ := firstScales_child_moment M hd ⟨hγ, hγmax⟩ hcstar hM hR n he he'
      (by linarith only [hp2] : 2 ≤ 4 * p) z' hbase₄.2.1
    have hbasey₈ := firstScales_child_moment M hd ⟨hγ, hγmax⟩ hcstar hM hR n he he'
      (by linarith only [hp2] : 2 ≤ 8 * p) z' hbase₈.2.1
    have hS₈ : (S (8 * p) (n + 2)).toReal ≤ B := by
      rw [← Real.exp_log (ENNReal.toReal_pos hbase₈.1.ne' hbase₈.2.1.ne)]
      apply Real.exp_le_exp.mpr
      refine (abs_le.1 hbase₈.2.2).2.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left (hpc.trans (hcc.trans hc₀max))
        (show 0 ≤ 8 * Ci by positivity)]
    have hX₂ : (∫⁻ ω, ENNReal.ofReal (‖X ω‖ ^ (2 * (4 * p))) ∂M.P.toMeasure) ≤
        ENNReal.ofReal B := by
      change (∫⁻ ω, ENNReal.ofReal (vecNorm (R₀ ω) ^ (2 * (4 * p))) ∂M.P.toMeasure) ≤ _
      rw [show 2 * (4 * p) = 8 * p by ring,
        ← ofReal_integral_eq_lintegral_ofReal hbasey₈.1
          (ae_of_all _ fun ω ↦ Real.rpow_nonneg (vecNorm_nonneg _) _), hbasey₈.2]
      exact ENNReal.ofReal_le_ofReal hS₈
    have hY (q : ℝ) (hq : 2 ≤ q) (hqp : q ≤ 16 * (4 * p)) :
        eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal ((Cs * Real.sqrt γ) * Real.sqrt q) := by
      rw [mul_assoc, mul_comm (Real.sqrt γ), ← Real.sqrt_mul (by linarith only [hq] : 0 ≤ q)]
      exact h₀ q (by linarith only [hq]) hqp
    have hXY (ω) : ‖X ω + Y ω‖ = vecNorm (H₀ ω) := by
      change vecNorm (R₀ ω + (H₀ ω - R₀ ω)) = _
      rw [add_sub_cancel]
    obtain ⟨hint, hdiff⟩ := firstScales_integral_defect
      (by linarith only [hp2] : 2 ≤ 4 * p) (by positivity : 0 ≤ Cs * Real.sqrt γ) hB.le
      hsmallS₄ (inc_lift_euclidean hmR₀) (inc_lift_euclidean (hm₀.sub hmR₀)) hbasey₄.1 hX₂ hY
    change Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ (4 * p)) M.P.toMeasure at hint
    change |(∫ ω, ‖X ω + Y ω‖ ^ (4 * p) ∂M.P.toMeasure) -
      ∫ ω, vecNorm (R₀ ω) ^ (4 * p) ∂M.P.toMeasure| ≤ _ at hdiff
    simp_rw [hXY] at hint hdiff
    have hmoment : (∫ ω, F ω ∂M.P.toMeasure) ≤ C := by
      have hS₄ : (S (4 * p) (n + 2)).toReal ≤ B := by
        rw [← Real.exp_log (ENNReal.toReal_pos hbase₄.1.ne' hbase₄.2.1.ne)]
        apply Real.exp_le_exp.mpr
        refine (abs_le.1 hbase₄.2.2).2.trans ?_
        nlinarith only [mul_le_mul_of_nonneg_left (hpc.trans (hcc.trans hc₀max))
          (show 0 ≤ 4 * Ci by positivity), hCi0]
      have h := (abs_le.1 hdiff).2
      change (∫ ω, F ω ∂M.P.toMeasure) - (∫ ω, vecNorm (R₀ ω) ^ (4 * p) ∂M.P.toMeasure) ≤ _ at h
      rw [hbasey₄.2] at h
      have hcap : 4 * Real.exp 1 * Real.sqrt (1 + B) * (4 * p) * (Cs * Real.sqrt γ) ≤
          16 * Real.exp 1 * Real.sqrt (1 + B) * Cs := by
        calc
          _ = (16 * Real.exp 1 * Real.sqrt (1 + B) * Cs) * (p * Real.sqrt γ) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) (hpc.trans (hcc.trans hc₀max))
      dsimp only [C]
      linarith only [h, hcap, hS₄, hCi0, hCf0, hD, hCs0, hCd, mul_nonneg hW hCs0.le]
    refine ⟨hint, hmoment, ?_⟩
    intro q hq hqp
    have hqt : 1 ≤ 2 * q := by linarith only [hq]
    have hTm := (ht γ p hrT M hM hR m (latticePt n z) g hg hgg).1 (cube (latticePt n z') n) hV
    have hTma : AEMeasurable T M.P.toMeasure := recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ) hTm.1
    have hqγg : 2 * q * (γ * (g : ℝ)) ≤ 16 * J₀ := by
      have hq' : 2 * q ≤ 16 * p ^ 2 := by nlinarith only [hqp, hp2, sq_nonneg (p - 1)]
      exact (mul_le_mul_of_nonneg_right hq' (by positivity)).trans
        (by nlinarith only [hpJ g hgg])
    have hTn : eLpNorm (fun ω ↦ matrixOperatorNorm (1 + T ω)) (ENNReal.ofReal (2 * q))
        M.P.toMeasure ≤ ENNReal.ofReal W := by
      refine (inc_fresh_op_moment hTma hqt (by positivity) hTm.2.2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have h16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      have hroot := Real.sqrt_le_sqrt hqγg
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * q), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
        h16] at hroot
      dsimp only [W]
      nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * Ct by positivity)]
    have hq₁ : q ≤ 16 * p := by linarith only [hqp, hp2]
    have hq₂ : 2 * q ≤ 16 * (4 * p) := by linarith only [hqp, hp2]
    have hqR : eLpNorm (fun ω ↦ vecNorm (H₀ ω - R₀ ω)) (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤
        ENNReal.ofReal (2 * Cs * Real.sqrt (q * γ)) := by
      refine (h₀ (2 * q) hqt hq₂).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hh : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hCs0.le (Real.sqrt_nonneg (q * γ)))]
    have hHm : eLpNorm (fun ω ↦ vecNorm (H ω - matVecMul (matTranspose (Q ω)) e'))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (Cs * Real.sqrt (q * γ)) :=
      hsϑ z m hm (by dsimp [m]; linarith only [hgg]) z' hz q hq hq₁
    have hdq := hd' γ p hrD M hM hR n g hg hgg z z' hz q hq hq₁
    have hres := inc_first_residual hmH hm₀ hTma he' hq (by positivity) (by positivity) (by positivity) hW
      hHm hdq hqR hTn
    refine hres.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [C]
    nlinarith only [show 0 ≤ (1 + Ci + Cf + 4 * D + B +
      16 * Real.exp 1 * Real.sqrt (1 + B) * Cs) * Real.sqrt (q * γ) by positivity]

end AnomalousScaling
