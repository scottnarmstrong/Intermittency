module

public import SpontaneousStochasticity.Bilinear.ScaledSample
public import SpontaneousStochasticity.Interfaces.Common
import SpontaneousStochasticity.Bilinear.BoundaryEnergy
import SpontaneousStochasticity.Bilinear.RegionalPowers
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import SpontaneousStochasticity.Perturb.HolderCalculus
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The spatial boundary estimate on the good-depth event -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set
open CutoffRegularity Holdercut Pairing Perturb
open scoped ENNReal

private theorem tile_power (m n : ℤ) (d : ℕ) {β : ℝ} :
    let R := (3 : ℝ) ^ m
    let s := (3 : ℝ) ^ (n + 3)
    let T := (3 : ℝ) ^ (β * ((m - n : ℤ) : ℝ))
    R ^ d * s * T * T = 27 * R ^ (d + 1) *
      (3 : ℝ) ^ (-(1 - 2 * β) * ((m - n : ℤ) : ℝ)) := by
  intro R s T
  have hrw : s = 27 * R * (3 : ℝ) ^ ((n - m : ℤ) : ℝ) := by
    dsimp only [s, R]
    rw [Real.rpow_intCast, mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      show m + (n - m) = n by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
    ring
  rw [hrw]
  calc
    _ = 27 * R ^ (d + 1) * ((3 : ℝ) ^ ((n - m : ℤ) : ℝ) * (T * T)) := by
      rw [pow_succ]
      ring
    _ = _ := by
      dsimp only [T]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 2
      push_cast
      ring

private theorem sample_gradient_ae {d : ℕ} {Q : Set (Vec d)}
    {u : H10Function Q} {v : ZeroTraceSobolev Q}
    (h : ZeroTraceSobolev.ofH10Function u = v) :
    (ZeroTraceSobolev.gradient v : Vec d → HilbertVec d) =ᵐ[volume.restrict Q]
      HilbertVec.ofVec ∘ u.toH1Function.grad := by
  rw [← h, ZeroTraceSobolev.gradient_ofH10Function]
  exact u.toH1Function.coeFn_gradToHilbertVectorL2

/-- On both signed cutoff regularity events, with depth at most M-n-3,
the boundary term for the killed resolvents has the source power
of viscosity. The load and energy bounds are uniform over both signs
and over all bounded data on that event. -/
theorem bilinear_boundary_sample (d : ℕ) (hd : 2 ≤ d + 1) (cstar Creg : ℝ)
    (hcs : 0 < cstar)
    (hreg : Interfaces.Common.isCutoffPairingRegularityConstant (d + 1) cstar Creg)
    {κ₁ : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ (kC : ℕ) (C1 gamma0 : ℝ), 0 < gamma0 ∧ ∃ hcap : gamma0 ≤ 1 / 32,
      ∀ (γ : ℝ) (hγ : 0 < γ) (hsmall : γ ≤ gamma0) (M : ℕ) (lam : Ioi (0 : ℝ)),
        ∃ C : ℝ, 0 < C ∧
          ∀ (P : ProbabilityMeasure (ShellSequence (d + 1))) (hP : ShellLaw (d + 1) γ cstar P)
            (ν : Ioi (0 : ℝ)), (ν : ℝ) ≤ 1 →
            let n := (M : ℤ) - ⌊(κ₁ / 4) * Real.logb 3 (ν : ℝ)⁻¹⌋
            let R := (3 : ℝ) ^ M
            let Q := openCube (0 : Vec (d + 1)) R
            let H := Q \ openCube 0 (R - 18 * (3 : ℝ) ^ n)
            let β := Creg * Real.sqrt γ
            let X := literalCutoffDepth hP ν C1 (1 - β) kC (M : ℤ) 0
            let hg := And.intro hγ (hsmall.trans hcap)
            let Z := fun (j : ShellSequence (d + 1)) (f : ScalarL2 Q) =>
              killedResolventOnSamples hg j 0 R ν.property lam.property.le f
            6 ≤ (M : ℤ) - n →
            Measurable X ∧
            (∀ l : ℕ, P.toMeasure {j | l ≤ X j} ≤
              ENNReal.ofReal (Creg * Real.exp (-Creg * ((l : ℝ) - Creg)))) ∧
            ∀ᵐ j ∂P.toMeasure, (X j : ℤ) ≤ (M : ℤ) - n - 3 →
              ∀ (f g : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) →
                MemLp g ∞ (volume.restrict Q) →
                ∀ χ : Vec (d + 1) → ℝ, Measurable χ → (∀ x ∈ H, 0 ≤ χ x ∧ χ x ≤ 1) →
                  |∫ x in H, χ x * ((ν : ℝ) * inner ℝ
                    (ZeroTraceSobolev.gradient (Z j f) x)
                    (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g) x))| ≤
                      C * (ν : ℝ) ^ (κ₁ / 8) * lpNorm f ∞ (volume.restrict Q) *
                        lpNorm g ∞ (volume.restrict Q) := by
  let D := d + 1
  obtain ⟨kC, C1, gR, _, _, hCreg, hgR, hRg, hRβ, htests⟩ := hreg
  obtain ⟨gD, hgD, _, hD⟩ := ABKHomogenization.effectiveDiffusivity_scaling_and_size D cstar hcs
  obtain ⟨C₀, hC₀, hload⟩ := bilinear_scaled_sample_load D hd
  let g0 := min gR gD
  have hC : 0 < Creg := zero_lt_one.trans_le hCreg
  refine ⟨kC, C1, g0, lt_min hgR hgD, (min_le_left _ _).trans hRg, ?_⟩
  intro γ hγ hsmall M lam
  let β := Creg * Real.sqrt γ
  let R := (3 : ℝ) ^ M
  let low := 1 / 2 * Real.sqrt (cstar / γ) * (3 : ℝ) ^ (γ * (M : ℝ))
  let A := Creg * ((Real.sqrt (4 * lam : ℝ))⁻¹ + (Real.sqrt low)⁻¹ * C₀ * R)
  let C := 2 * (D : ℝ) * 27 * R ^ D * A ^ 2 * Real.sqrt 3
  have hl : 0 < low := by dsimp only [low]; positivity
  have hlam : 0 < (lam : ℝ) := lam.property
  have hR : 0 < R := pow_pos (by norm_num) _
  have hA : 0 < A := by dsimp only [A]; positivity
  have hCpos : 0 < C := by dsimp only [C, D]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro P hP ν hν₁ n _ Q H _ X hg Z hn
  have hsmallR := hsmall.trans (min_le_left gR gD)
  have hβ₀ : 0 < β := mul_pos hC (Real.sqrt_pos.2 hγ)
  have hβ₁ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmallR) hC.le).trans hRβ
  have hα : 0 < 1 - β := by linarith only [hβ₁]
  have hsize := hD γ hγ (hsmall.trans (min_le_right gR gD)) P hP (M : ℤ) ν
  let σ := (effectiveDiffusivity P hP (M : ℤ) ν : ℝ)
  have hσ : low ≤ σ := by
    simpa only [Int.cast_natCast] using hsize.2.2.2.1
  obtain ⟨_, _, hXm, _, htail, hae⟩ := htests hP hsmallR M 0 ν (1 - β) hα le_rfl
  refine ⟨hXm, fun l => ?_, ?_⟩
  · have he : -((1 - (1 - β)) ^ 2 * ((l : ℝ) - Creg)) / (Creg * γ) =
        -Creg * ((l : ℝ) - Creg) := by
      rw [sub_sub_cancel]
      dsimp only [β]
      rw [mul_pow, Real.sq_sqrt hγ.le]
      field_simp [hγ.ne']
    rw [← he]
    exact htail l
  · filter_upwards [hae] with j hj
    obtain ⟨_, hjreg, htest⟩ := hj
    intro hX f g hf hg' χ hχ hχH
    let s := (3 : ℝ) ^ (n + 3)
    let w := 9 * (3 : ℝ) ^ n
    let T := (3 : ℝ) ^ (β * (((M : ℤ) - n : ℤ) : ℝ))
    have hs : 0 < s := zpow_pos (by norm_num) _
    have hw : w < s := by
      dsimp only [w, s]
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
      linarith only [zpow_pos (by norm_num : (0 : ℝ) < 3) n]
    let jreg : OmegaReg D γ := ⟨j, hjreg⟩
    have hβlt : β < 1 := hβ₁.trans_lt (by norm_num)
    have hsign (sgn : Bool) (a : ScalarL2 Q) (ha : MemLp a ∞ (volume.restrict Q)) :
        let b := if sgn then jreg else killedNegateSample jreg
        let sj := if sgn then j else ShellField.negateSequence j
        ∃ u : H10Function Q,
          (ZeroTraceSobolev.gradient (Z sj a) : Vec D → HilbertVec D) =ᵐ[volume.restrict Q]
            HilbertVec.ofVec ∘ u.toH1Function.grad ∧
          ∀ y ∈ Q, Real.sqrt (ν : ℝ) * normalizedL2On (Classical.truncatedOpenCube 0 y R s)
              (fun x => Real.sqrt (vecNormSq (u.toH1Function.grad x))) ≤
              A * T * lpNorm a ∞ (volume.restrict Q) := by
      intro b sj
      obtain ⟨u, g₀, hu, _, _, hE, hweak, _, hS, _, hSbound, _⟩ :=
        hload hg b M ν lam β hβ₀ hβlt a ha
      have hRj : killedResolvent hg b 0 R ν.property lam.property.le a = Z sj a := by
        have hn : ShellField.negateSequence j ∈ OmegaReg (d + 1) γ := (killedNegateSample jreg).property
        cases sgn
        · change killedResolvent hg (killedNegateSample jreg) 0 R ν.property lam.property.le a =
            killedResolventOnSamples hg (ShellField.negateSequence j) 0 R ν.property lam.property.le a
          simp only [killedResolventOnSamples, dite_eq_left hn, killedNegateSample, jreg]
        · change killedResolvent hg jreg 0 R ν.property lam.property.le a =
            killedResolventOnSamples hg j 0 R ν.property lam.property.le a
          simp only [killedResolventOnSamples, dite_eq_left hjreg, jreg]
      refine ⟨u, sample_gradient_ae (hu.trans hRj), ?_⟩
      intro y hy
      have hG : holdercutDataSeminorm Q g₀ ≤
          pairingHolderSeminormOn (closure Q) (1 / 2) (HilbertVec.ofVec ∘ g₀) := by
        rw [perturb_half_holder_data]
        exact perturb_holder_mono subset_closure
      have hwk : IsDivFormWeakSolutionOn (fun x => (ν : ℝ) • (1 : Mat D) +
          (if sgn then (1 : ℝ) else -1) • anchoredStream hg jreg x) Q u.toH1Function g₀ := by
        cases sgn
        · simpa only [b, Bool.false_eq_true, ite_false, killed_anchoredStream_negate, neg_one_smul] using hweak
        · simpa only [b, ite_true, one_smul] using hweak
      have hU : y ∈ closure Q ∩ Q := ⟨subset_closure hy, hy⟩
      have hscale : n + 3 ≤ (M : ℤ) - (X j : ℤ) := by omega
      have htestNat := htest sgn none (by simp)
      simp only [zpow_natCast, Int.cast_natCast, Option.elim_none, sub_sub_cancel] at htestNat
      have hpatch := (htestNat g₀ (hG.trans_lt hS) u.toH1Function hwk
        _ (Or.inr ⟨rfl, u, rfl⟩)).2 y hU (n + 3) hscale
      have hcoef : (Real.sqrt σ)⁻¹ ≤ (Real.sqrt low)⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 hl) (Real.sqrt_le_sqrt hσ)
      have hsen := (ENNReal.toReal_mono hS.ne hG).trans hSbound
      let F := lpNorm a ∞ (volume.restrict Q)
      let L := (3 : ℝ) ^ ((M : ℝ) / 2)
      have hL : 0 ≤ L := by dsimp only [L]; positivity
      have hF : 0 ≤ F := lpNorm_nonneg
      have hforce : (Real.sqrt σ)⁻¹ * L * (holdercutDataSeminorm Q g₀).toReal ≤
          (Real.sqrt low)⁻¹ * C₀ * R * F := by
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hcoef hL) hsen
          ENNReal.toReal_nonneg (by positivity)
        refine hprod.trans_eq ?_
        have hL₂ : R = L * L := by
          dsimp only [R, L]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
            show (M : ℝ) / 2 + M / 2 = M by ring, Real.rpow_natCast]
        rw [hL₂]
        ring
      have hp : (3 : ℝ) ^ (β * ((M : ℝ) - ((n + 3 : ℤ) : ℝ))) ≤ T := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_add]
        apply mul_le_mul_of_nonneg_left _ hβ₀.le
        norm_num
        linarith
      have hsummed := add_le_add hE hforce
      refine hpatch.trans ?_
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le) hsummed
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)) (by positivity))
        (by dsimp only [T]; positivity)
      exact ht.trans_eq (by dsimp only [A]; ring)
    obtain ⟨u, hu, hU⟩ := hsign true f hf
    obtain ⟨v, hv, hV⟩ := hsign false g hg'
    simp only [Bool.false_eq_true, ite_false, ite_true] at hu hv
    let N := (3 : ℕ) ^ ((M : ℤ) - n - 3).toNat
    let : NeZero N := ⟨pow_ne_zero _ (by norm_num)⟩
    have hRs : R = (N : ℝ) * s := by
      have hcast : ((((M : ℤ) - n - 3).toNat : ℕ) : ℤ) = (M : ℤ) - n - 3 :=
        Int.toNat_of_nonneg (by omega)
      dsimp only [R, N, s]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast, hcast,
        ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      congr 1
      omega
    have ha1 : MemLp (HilbertVec.ofVec ∘ u.toH1Function.grad) 2 (volume.restrict Q) :=
      (Lp.memLp _).ae_eq hu
    have ha2 : MemLp (HilbertVec.ofVec ∘ v.toH1Function.grad) 2 (volume.restrict Q) :=
      (Lp.memLp _).ae_eq hv
    have hgeo (x : Vec D) :
        x ∈ H ↔ x ∈ openCube 0 ((N : ℝ) * s) \ openCube 0 ((N : ℝ) * s - 2 * w) := by
      change x ∈ openCube 0 R \ openCube 0 (R - 18 * (3 : ℝ) ^ n) ↔ _
      rw [← hRs]
      dsimp only [w]
      rw [show 2 * (9 * (3 : ℝ) ^ n) = 18 * (3 : ℝ) ^ n by ring]
    have hHe : H = openCube (0 : Vec D) ((N : ℝ) * s) \ openCube 0 ((N : ℝ) * s - 2 * w) :=
      Set.ext hgeo
    let F := lpNorm f ∞ (volume.restrict Q)
    let G := lpNorm g ∞ (volume.restrict Q)
    have hF : 0 ≤ F := lpNorm_nonneg
    have hG : 0 ≤ G := lpNorm_nonneg
    have hE := bilinear_boundary_energy_le d N hs hw ν.property.le
      (show 0 ≤ A * T * F by dsimp only [T]; positivity)
      (u := u.toH1Function.grad) (v := v.toH1Function.grad) hχ
      (by rw [← hRs]; exact ha1) (by rw [← hRs]; exact ha2)
      (by rw [← hHe]; exact hχH)
      (by rw [← hRs]; exact hU) (by rw [← hRs]; exact hV)
    rw [← hHe, ← hRs] at hE
    have hμ : volume.restrict H ≤ volume.restrict Q := Measure.restrict_mono sdiff_subset le_rfl
    rw [show (∫ x in H, χ x * ((ν : ℝ) * inner ℝ (ZeroTraceSobolev.gradient (Z j f) x)
        (ZeroTraceSobolev.gradient (Z (ShellField.negateSequence j) g) x))) =
        ∫ x in H, χ x * ((ν : ℝ) * vecDot (u.toH1Function.grad x) (v.toH1Function.grad x)) by
      apply integral_congr_ae
      filter_upwards [hu.filter_mono (ae_mono hμ), hv.filter_mono (ae_mono hμ)] with x hx hx'
      rw [hx, hx']
      simp only [PiLp.inner_apply, Real.inner_apply, vecDot, Function.comp_apply]]
    refine hE.trans ?_
    have ht := tile_power (M : ℤ) n d (β := β)
    rw [zpow_natCast] at ht
    have hp : (3 : ℝ) ^ (-(1 - 2 * β) * (((M : ℤ) - n : ℤ) : ℝ)) ≤
        Real.sqrt 3 * (ν : ℝ) ^ (κ₁ / 8) :=
      bilinear_boundary_power_le hκ₁ ν.property hν₁ hβ₁ (M : ℤ)
    calc
      _ = 2 * (D : ℝ) * (R ^ d * s * T * T) * (A ^ 2 * F * G) := by
        simp only [D, Nat.cast_add, Nat.cast_one, G]
        ring
      _ ≤ C * (ν : ℝ) ^ (κ₁ / 8) * F * G := by
        rw [show R ^ d * s * T * T = 27 * R ^ D *
          (3 : ℝ) ^ (-(1 - 2 * β) * (((M : ℤ) - n : ℤ) : ℝ)) from ht]
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * (D : ℝ) * (27 * R ^ D) by positivity))
          (show 0 ≤ A ^ 2 * F * G by positivity)
        have he : 2 * (D : ℝ) * (27 * R ^ D) * (Real.sqrt 3 * (ν : ℝ) ^ (κ₁ / 8)) *
            (A ^ 2 * F * G) = C * (ν : ℝ) ^ (κ₁ / 8) * F * G := by
          dsimp only [C]
          ring
        simpa only [mul_assoc] using hh.trans_eq he

end SpontaneousStochasticity.Bilinear
