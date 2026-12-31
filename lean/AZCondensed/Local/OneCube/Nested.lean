module

public import AZCondensed.Prelim.LocalCube2.Pythagoras
public import AZCondensed.Prelim.LocalCube2.Telescoping
import AZCondensed.Prelim.LocalCube.HarmonicInterior
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddCompose
import Algsuperdiff.Section4.Provider.ExcessDecay.CubeMoments
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment

/-! # Nested cube oscillation and affine excess -/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section4.Provider.Schauder Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open AZCondensed.Prelim
open scoped ENNReal

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

private theorem cube_semis_add (z : Vec d) (a : ℤ) (f g : Vec d → ℝ)
    (hf : MemLp f 2 (volume.restrict (cube z a)))
    (hg : MemLp g 2 (volume.restrict (cube z a))) :
    oscillationScaled a (cube z a) (f + g) ≤
      oscillationScaled a (cube z a) f + oscillationScaled a (cube z a) g ∧
    affineExcessScaled a (cube z a) (f + g) ≤
      affineExcessScaled a (cube z a) f + affineExcessScaled a (cube z a) g := by
  let U := cube z a
  have hm : MeasurableSet U := by
    change MeasurableSet (cube z a)
    rw [cube_eq_axisCube]
    exact measurableSet_axisCube _ _
  have hvol : 0 < (volume U).toReal := by rw [volume_cube_toReal z a]; positivity
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.1 hvol).2.ne
  have haff (c : ℝ) (p : Vec d) : MemLp (affineEval c p) 2 (volume.restrict U) :=
    memLp_affineEval_of_sandwich (by positivity) hm (cube_eq_axisCube z a).le c p
  let p := affineMinimizerPair U f
  let q := affineMinimizerPair U g
  have hp : IsAffineMinimizer U f p.1 p.2 :=
    isAffineMinimizer_affineMinimizerPair (affineMinimizerPair_cube_formula z a f hf).2.2.1.exists
  have hq : IsAffineMinimizer U g q.1 q.2 :=
    isAffineMinimizer_affineMinimizerPair (affineMinimizerPair_cube_formula z a g hg).2.2.1.exists
  constructor
  · have hmean : volumeAverage U (f + g) = volumeAverage U f + volumeAverage U g := by
      unfold volumeAverage
      simp only [Pi.add_apply]
      rw [integral_add (hf.integrable one_le_two) (hg.integrable one_le_two), mul_add]
    have h := normalizedL2On_add_le (hf.sub (memLp_const (volumeAverage U f)))
      (hg.sub (memLp_const (volumeAverage U g)))
    have he : (fun x ↦ f x + g x - volumeAverage U (f + g)) =
        fun x ↦ (f x - volumeAverage U f) + (g x - volumeAverage U g) := by
      funext x
      rw [hmean]
      ring
    unfold oscillationScaled
    change (3 : ℝ) ^ (-a) * normalizedL2On U (fun x ↦ f x + g x - volumeAverage U (f + g)) ≤ _
    rw [he, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h := normalizedL2On_add_le (hf.sub (haff p.1 p.2)) (hg.sub (haff q.1 q.2))
    have he : (fun x ↦ (f x - affineEval p.1 p.2 x) + (g x - affineEval q.1 q.2 x)) =
        fun x ↦ (f + g) x - affineEval (p.1 + q.1) (p.2 + q.2) x := by
      funext x
      simp only [Pi.add_apply, affineEval, vecDot_add_left]
      ring
    simp only [Pi.sub_apply] at h
    rw [he] at h
    have hraw := (affineExcessRaw_le_affineDistOn U (f + g) (p.1 + q.1) (p.2 + q.2)).trans h
    change affineExcessRaw U (f + g) ≤ affineDistOn U f p.1 p.2 + affineDistOn U g q.1 q.2 at hraw
    rw [hp, hq] at hraw
    unfold affineExcessScaled
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hraw (by positivity)

private theorem cube_semis_le_norm (z : Vec d) (a : ℤ) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume.restrict (cube z a))) :
    oscillationScaled a (cube z a) f ≤ (3 : ℝ) ^ (-a) * normalizedL2On (cube z a) f ∧
    affineExcessScaled a (cube z a) f ≤ (3 : ℝ) ^ (-a) * normalizedL2On (cube z a) f := by
  have hvol : 0 < (volume (cube z a)).toReal := by rw [volume_cube_toReal]; positivity
  let : IsFiniteMeasure (volume.restrict (cube z a)) :=
    isFiniteMeasure_restrict.2 (ENNReal.toReal_pos_iff.1 hvol).2.ne
  constructor
  · unfold oscillationScaled
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_zero] using normalizedL2On_sub_average_le_sub_const
      (ENNReal.toReal_pos_iff.1 hvol).1 (ENNReal.toReal_pos_iff.1 hvol).2.ne
      (hf.integrable one_le_two) hf.integrable_sq 0
  · unfold affineExcessScaled
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_zero] using affineExcessRaw_le_normalizedL2On_sub_const (cube z a) f 0

private theorem cube_semis_congr (z : Vec d) (a : ℤ) {f g : Vec d → ℝ}
    (h : Set.EqOn f g (cube z a)) :
    oscillationScaled a (cube z a) f = oscillationScaled a (cube z a) g ∧
    affineExcessScaled a (cube z a) f = affineExcessScaled a (cube z a) g := by
  let U := cube z a
  have hm : MeasurableSet U := by
    change MeasurableSet (cube z a)
    rw [cube_eq_axisCube]
    exact measurableSet_axisCube _ _
  have hae := ae_eq_restrict_of_eqOn hm h
  have hmean : volumeAverage U f = volumeAverage U g := by
    unfold volumeAverage
    rw [integral_congr_ae hae]
  constructor
  · unfold oscillationScaled
    change _ * normalizedL2On U (fun x ↦ f x - volumeAverage U f) = _
    rw [hmean]
    congr 1
    apply Algsuperdiff.Section4.Provider.Schauder.normalizedL2On_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  · unfold affineExcessScaled
    rw [affineExcessRaw_congr_ae hae]

private theorem semis_sum_add (z : Vec d) (a : ℤ)
    (S : (Vec d → ℝ) → ℝ)
    (hadd : ∀ f g : Vec d → ℝ, MemLp f 2 (volume.restrict (cube z a)) →
      MemLp g 2 (volume.restrict (cube z a)) → S (f + g) ≤ S f + S g)
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume.restrict (cube z a)))
    (g : ℤ → Vec d → ℝ) (s : Finset ℤ)
    (hg : ∀ j ∈ s, MemLp (g j) 2 (volume.restrict (cube z a))) :
    S (fun x ↦ f x + ∑ j ∈ s, g j x) ≤ S f + ∑ j ∈ s, S (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hm := memLp_finsetSum s (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
    have he : (fun x ↦ f x + ∑ k ∈ insert j s, g k x) =
        (fun x ↦ f x + ∑ k ∈ s, g k x) + g j := by
      funext x
      rw [Finset.sum_insert hj, Pi.add_apply]
      ring
    rw [he, Finset.sum_insert hj]
    exact (hadd _ _ (hf.add hm) (hg j (Finset.mem_insert_self _ _))).trans
      (by
        have h := ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))
        change S (f + fun x ↦ ∑ k ∈ s, g k x) ≤ _ at h
        linarith only [h])

private theorem weighted_chain_sum (a b : ℤ) (hab : a < b)
    (r δ w : ℤ → ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hr : ∀ j, 0 ≤ r j) (hw : ∀ j, 0 ≤ w j)
    (hwstep : ∀ j, w j ≤ 3 * w (j+1))
    (hδ : ∀ j, a < j → j < b → δ j ≤ r j + K * r (j+1))
    (hb : δ b ≤ r b + E) :
    ∑ j ∈ Finset.Ioc a b, w j * δ j ≤
      (1 + 3*K) * (∑ j ∈ Finset.Ioc a b, w j * r j) + w b * E := by
  have hmem : b ∈ Finset.Ioc a b := Finset.mem_Ioc.2 ⟨hab, le_rfl⟩
  have hshift : (∑ j ∈ Finset.Ioo a b, w (j+1) * r (j+1)) ≤
      ∑ j ∈ Finset.Ioc a b, w j * r j := by
    have heq : (∑ j ∈ Finset.Ioo a b, w (j+1) * r (j+1)) =
        ∑ j ∈ Finset.Ioc (a+1) b, w j * r j := by
      apply Finset.sum_bij (fun j _ ↦ j+1)
      · intro j hj
        have h := Finset.mem_Ioo.1 hj
        exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩
      · intro i _ j _ h
        omega
      · intro j hj
        have h := Finset.mem_Ioc.1 hj
        exact ⟨j-1, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, by omega⟩
      · intros
        rfl
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      have h := Finset.mem_Ioc.1 hj
      exact Finset.mem_Ioc.2 ⟨by omega, h.2⟩
    · intro j _ _
      exact mul_nonneg (hw j) (hr j)
  have hsum : ∑ j ∈ Finset.Ioo a b, w j * δ j ≤
      (∑ j ∈ Finset.Ioo a b, w j * r j) + 3*K * ∑ j ∈ Finset.Ioc a b, w j * r j := by
    calc
      _ ≤ ∑ j ∈ Finset.Ioo a b, (w j * r j + 3*K * (w (j+1) * r (j+1))) := by
        apply Finset.sum_le_sum
        intro j hj
        have h := Finset.mem_Ioo.1 hj
        have h₁ := mul_le_mul_of_nonneg_left (hδ j h.1 h.2) (hw j)
        have h₂ := mul_le_mul_of_nonneg_right (hwstep j) (mul_nonneg hK (hr (j+1)))
        nlinarith only [h₁, h₂]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hshift (by positivity)) _
  have hlast := mul_le_mul_of_nonneg_left hb (hw b)
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ (fun j ↦ w j * r j) hmem,
    Finset.Ioc_erase_right]
  rw [← Finset.sum_erase_add _ (fun j ↦ w j * r j) hmem, Finset.Ioc_erase_right] at hsum
  linarith only [hsum, hlast]

/-- For an axis-aligned chain and classical harmonic representatives, the
telescoping residuals control oscillation and affine excess. -/
theorem exists_nestedCube_oscillation_excess (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℤ), a ≤ b →
      ∀ (z : ℤ → Vec d),
      (∀ j k : ℤ, a ≤ j → j ≤ k → k ≤ b → cube (z j) j ⊆ cube (z k) k) →
      (∀ j : ℤ, a < j → j ≤ b → ∀ x ∈ cube (z (j-1)) (j-1),
        Metric.ball x ((3 : ℝ) ^ (j-2)) ⊆ cube (z j) j) →
      ∀ (u : Vec d → ℝ), MemLp u 2 (volume.restrict (cube (z b) b)) →
      ∀ (v : ℤ → Vec d → ℝ),
      (∀ j : ℤ, a < j → j ≤ b → MemLp (v j) 2 (volume.restrict (cube (z j) j)) ∧
        HarmonicOnNhd (v j ∘ toEuc.symm) (toEuc '' cube (z j) j)) →
      let D := fun j : ℤ ↦ cube (z j) j
      let r := fun j : ℤ ↦ (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ u x - v j x)
      oscillationScaled a (D a) u ≤ C * oscillationScaled b (D b) u +
        C * ∑ j ∈ Finset.Ioc a b, r j ∧
      affineExcessScaled a (D a) u ≤ C * (3 : ℝ) ^ (-(b-a)) * affineExcessScaled b (D b) u +
        C * ∑ j ∈ Finset.Ioc a b, (3 : ℝ) ^ (-(j-a)) * r j := by
  obtain ⟨C₀, hC₀, hc⟩ := exists_harmonic_interior_oscillation_excess d
  let K := (3 : ℝ) ^ (1 + (d : ℝ) / 2)
  let H := C₀ ^ 2
  let C := 1 + 3*K + H*(1+3*K) + H
  have hK : 0 ≤ K := Real.rpow_nonneg (by norm_num) _
  have hH : 0 ≤ H := sq_nonneg _
  have hC : 1 ≤ C := by dsimp [C]; nlinarith only [hK, hH, mul_nonneg hH hK]
  refine ⟨C, by linarith only [hC], ?_⟩
  intro a b hab z hsub hsep u hu v hv D r
  rcases hab.eq_or_lt with rfl | hab
  · simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero, sub_self, neg_zero, zpow_zero, mul_one]
    exact ⟨le_mul_of_one_le_left (oscillationScaled_nonneg _ _ _) hC,
      le_mul_of_one_le_left (mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)) hC⟩
  let p := affineMinimizerPair (D b) u
  let ell := affineEval p.1 p.2
  let v' := fun j : ℤ ↦ if j = b+1 then ell else v j
  have hv' (j : ℤ) (hj : a < j) (hjb : j ≤ b) : v' j = v j :=
    ite_eq_right (by omega)
  have hterm : Set.EqOn (v' (b+1)) ell (D b) := by
    simp only [v', ite_true]
    exact Set.eqOn_refl _ _
  obtain ⟨hdecomp, hinit, hdiff, hlast⟩ := nestedCube_approximants_telescoping a b hab z
    hsub hsep u hu v' (fun j hj hjb ↦ by rw [hv' j hj hjb]; exact hv j hj hjb) hterm
  let δ := fun j : ℤ ↦ (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ v' j x - v' (j+1) x)
  let M := oscillationScaled a (D a)
  let E := affineExcessScaled a (D a)
  let R := affineExcessScaled b (D b) u
  let G := fun j : ℤ ↦ fun x ↦ v' j x - v' (j+1) x
  let f := fun x ↦ u x - v' (a+1) x
  have hf : MemLp f 2 (volume.restrict (D a)) := by
    apply MemLp.sub (hu.mono_measure (Measure.restrict_mono (hsub a b le_rfl hab.le le_rfl) le_rfl))
    rw [hv' (a+1) (by omega) (by omega)]
    exact ((hv (a+1) (by omega) (by omega)).1).mono_measure
      (Measure.restrict_mono (hsub a (a+1) le_rfl (by omega) (by omega)) le_rfl)
  have he (j : ℤ) : MemLp ell 2 (volume.restrict (D j)) := by
    have hD := cube_eq_axisCube (z j) j
    exact memLp_affineEval_of_sandwich (by positivity) (hD ▸ measurableSet_axisCube _ _)
      hD.le p.1 p.2
  have hG (j : ℤ) (hj : a < j) (hjb : j ≤ b) :
      MemLp (G j) 2 (volume.restrict (D j)) ∧
        HarmonicOnNhd (G j ∘ toEuc.symm) (toEuc '' D j) := by
    rw [show G j = fun x ↦ v j x - v' (j+1) x from by simp [G, hv' j hj hjb]]
    by_cases hjb' : j = b
    · subst j
      have h' : v' (b+1) = ell := ite_eq_left rfl
      rw [h']
      exact ⟨(hv b hj hjb).1.sub (he b),
        harmonicOnNhd_sub_vec_affine (hv b hj hjb).2 p.1 p.2⟩
    · rw [hv' (j+1) (by omega) (by omega)]
      have hs := hsub j (j+1) hj.le (by omega) (by omega)
      exact ⟨(hv j hj hjb).1.sub ((hv (j+1) (by omega) (by omega)).1.mono_measure
        (Measure.restrict_mono hs le_rfl)),
        (hv j hj hjb).2.sub ((hv (j+1) (by omega) (by omega)).2.mono (Set.image_mono hs))⟩
  have hsmall (j : ℤ) (hj : j ∈ Finset.Ioc a b) :
      MemLp (G j) 2 (volume.restrict (D a)) :=
    (hG j (Finset.mem_Ioc.1 hj).1 (Finset.mem_Ioc.1 hj).2).1.mono_measure
      (Measure.restrict_mono (hsub a j le_rfl (Finset.mem_Ioc.1 hj).1.le (Finset.mem_Ioc.1 hj).2) le_rfl)
  have hlocal (j : ℤ) (hj : j ∈ Finset.Ioc a b) :
      M (G j) ≤ H * δ j ∧ E (G j) ≤ H * (3 : ℝ) ^ (-(j-a)) * δ j := by
    obtain ⟨haj, hjb⟩ := Finset.mem_Ioc.1 hj
    have hsep' : ∀ x ∈ D a, Metric.ball x ((3 : ℝ) ^ (j-2)) ⊆ D j :=
      fun x hx ↦ hsep j haj hjb x (hsub a (j-1) le_rfl (by omega) (by omega) hx)
    have h := hc (z j) (z a) j a (G j) (hG j haj hjb).1 (hG j haj hjb).2 hsep'
    have h' := h.2.2.1.trans (mul_le_mul_of_nonneg_left h.2.2.2 hC₀.le)
    rw [mul_assoc C₀] at h'
    change M (G j) + (3 : ℝ) ^ (j-a) * E (G j) ≤ C₀ * (C₀ * δ j) at h'
    have hE0 : 0 ≤ E (G j) := mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
    have hM0 := oscillationScaled_nonneg a (D a) (G j)
    have hpw : 0 < (3 : ℝ) ^ (j-a) := by positivity
    constructor
    · dsimp [H]
      nlinarith only [h', mul_nonneg hpw.le hE0]
    · have h'' : (3 : ℝ) ^ (j-a) * E (G j) ≤ H * δ j := by
        dsimp [H]
        nlinarith only [h', hM0]
      calc
        _ ≤ ((3 : ℝ) ^ (j-a))⁻¹ * (H * δ j) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hpw, mul_comm]
          exact h''
        _ = _ := by rw [zpow_neg]; ring
  have hr0 (j : ℤ) : 0 ≤ r j := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hr' (j : ℤ) (hj : a < j) (hjb : j ≤ b) :
      (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ u x - v' j x) = r j := by
    rw [hv' j hj hjb]
  have hδ j (hj : a < j) (hjb : j < b) : δ j ≤ r j + K * r (j+1) := by
    have h := hdiff j hj hjb
    change δ j ≤ (3 : ℝ) ^ (-j) * normalizedL2On (D j) (fun x ↦ u x - v' j x) +
      K * ((3 : ℝ) ^ (-(j+1)) * normalizedL2On (D (j+1)) (fun x ↦ u x - v' (j+1) x)) at h
    rw [hr' j hj hjb.le, hr' (j+1) (by omega) (by omega)] at h
    exact h
  have hδb : δ b ≤ r b + R := by
    change δ b ≤ (3 : ℝ) ^ (-b) * normalizedL2On (D b) (fun x ↦ u x - v' b x) + R at hlast
    rw [hr' b hab le_rfl] at hlast
    exact hlast
  have hinit' : (3 : ℝ) ^ (-a) * normalizedL2On (D a) f ≤ K * r (a+1) := by
    change (3 : ℝ) ^ (-a) * normalizedL2On (D a) f ≤
      K * ((3 : ℝ) ^ (-(a+1)) * normalizedL2On (D (a+1)) (fun x ↦ u x - v' (a+1) x)) at hinit
    rw [hr' (a+1) (by omega) (by omega)] at hinit
    exact hinit
  have hR : 0 ≤ R := mul_nonneg (by positivity) (affineExcessRaw_nonneg _ _)
  have hMeq (j : ℤ) : oscillationScaled j (D j) ell = slopeMagnitude p.2 / (2 * Real.sqrt 3) := by
    unfold oscillationScaled
    dsimp only [D, ell]
    rw [cube_eq_axisCube, normalizedL2On_axisCube_affineEval_sub_average _ (by positivity)]
    rw [zpow_neg]
    field_simp
  have hEell : E ell = 0 := by
    have h := affineExcessRaw_le_affineDistOn (D a) ell p.1 p.2
    have hzero : affineDistOn (D a) ell p.1 p.2 = 0 := by
      simp [affineDistOn, ell, normalizedL2On, volumeAverage]
    rw [hzero] at h
    unfold E affineExcessScaled
    rw [le_antisymm h (affineExcessRaw_nonneg _ _), mul_zero]
  have hP := (oscillationScaled_sq_eq_excess_add_affine (z b) b u hu).1
  change oscillationScaled b (D b) u ^ 2 = R ^ 2 + oscillationScaled b (D b) ell ^ 2 at hP
  have hMell : M ell ≤ oscillationScaled b (D b) u := by
    rw [show M ell = oscillationScaled b (D b) ell from (hMeq a).trans (hMeq b).symm]
    exact (sq_le_sq₀ (oscillationScaled_nonneg _ _ _) (oscillationScaled_nonneg _ _ _)).1
      (by nlinarith only [hP, sq_nonneg R])
  have hRM : R ≤ oscillationScaled b (D b) u :=
    (sq_le_sq₀ hR (oscillationScaled_nonneg _ _ _)).1 (by
      have h := sq_nonneg (oscillationScaled b (D b) ell)
      linarith only [hP, h])
  have hdec : Set.EqOn u (fun x ↦ (ell x + f x) + ∑ j ∈ Finset.Ioc a b, G j x) (D a) :=
    hdecomp
  have hm0 := (cube_semis_add (z a) a ell f (he a) hf).1
  have he0 := (cube_semis_add (z a) a ell f (he a) hf).2
  have hf0 := cube_semis_le_norm (z a) a f hf
  have hMsum := semis_sum_add (z a) a M (fun f g hf hg ↦ (cube_semis_add (z a) a f g hf hg).1)
    (ell + f) ((he a).add hf) G (Finset.Ioc a b) hsmall
  have hEsum := semis_sum_add (z a) a E (fun f g hf hg ↦ (cube_semis_add (z a) a f g hf hg).2)
    (ell + f) ((he a).add hf) G (Finset.Ioc a b) hsmall
  change M (ell + f) ≤ M ell + M f at hm0
  change E (ell + f) ≤ E ell + E f at he0
  have hfM : M f ≤ (3 : ℝ) ^ (-a) * normalizedL2On (D a) f := hf0.1
  have hfE : E f ≤ (3 : ℝ) ^ (-a) * normalizedL2On (D a) f := hf0.2
  have hMc : M u = M (fun x ↦ (ell + f) x + ∑ j ∈ Finset.Ioc a b, G j x) :=
    (cube_semis_congr (z a) a hdec).1
  have hEc : E u = E (fun x ↦ (ell + f) x + ∑ j ∈ Finset.Ioc a b, G j x) :=
    (cube_semis_congr (z a) a hdec).2
  rw [← hMc] at hMsum
  rw [← hEc] at hEsum
  have hMδ : ∑ j ∈ Finset.Ioc a b, M (G j) ≤ H * ((1+3*K) *
      (∑ j ∈ Finset.Ioc a b, r j) + R) := by
    calc
      _ ≤ ∑ j ∈ Finset.Ioc a b, H * δ j := Finset.sum_le_sum fun j hj ↦ (hlocal j hj).1
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hH
        simpa only [one_mul] using weighted_chain_sum a b hab r δ (fun _ ↦ 1) K R hK hr0
          (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) hδ hδb
  let w := fun j : ℤ ↦ (3 : ℝ) ^ (-(j-a))
  have hw (j : ℤ) : 0 ≤ w j := by dsimp [w]; positivity
  have hwstep (j : ℤ) : w j = 3 * w (j+1) := by
    dsimp [w]
    conv_rhs => enter [1]; rw [← zpow_one (3 : ℝ)]
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hEδ : ∑ j ∈ Finset.Ioc a b, E (G j) ≤ H * ((1+3*K) *
      (∑ j ∈ Finset.Ioc a b, w j * r j) + w b * R) := by
    calc
      _ ≤ ∑ j ∈ Finset.Ioc a b, H * (w j * δ j) := Finset.sum_le_sum fun j hj ↦
        (hlocal j hj).2.trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (weighted_chain_sum a b hab r δ w K R hK hr0 hw
          (fun j ↦ (hwstep j).le) hδ hδb) hH
  have hmR : r (a+1) ≤ ∑ j ∈ Finset.Ioc a b, r j :=
    Finset.single_le_sum (fun j _ ↦ hr0 j) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
  have heR : r (a+1) ≤ 3 * ∑ j ∈ Finset.Ioc a b, w j * r j := by
    have h := Finset.single_le_sum (f := fun j ↦ w j * r j) (fun j _ ↦ mul_nonneg (hw j) (hr0 j))
      (show a + 1 ∈ Finset.Ioc a b from Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
    have hweight : w (a+1) = 1/3 := by dsimp [w]; rw [show -(a+1-a) = -1 by omega]; norm_num
    rw [hweight] at h
    linarith only [h]
  have hmR0 := Finset.sum_nonneg (s := Finset.Ioc a b) (fun j _ ↦ hr0 j)
  have heR0 := Finset.sum_nonneg (s := Finset.Ioc a b) (fun j _ ↦ mul_nonneg (hw j) (hr0 j))
  have hMfinal : M u ≤ (1+H) * oscillationScaled b (D b) u +
      (K+H*(1+3*K)) * ∑ j ∈ Finset.Ioc a b, r j := by
    have h₁ := mul_le_mul_of_nonneg_left hmR hK
    have h₂ := mul_le_mul_of_nonneg_left hRM hH
    nlinarith only [hMsum, hm0, hfM, hinit', hMell, hMδ, h₁, h₂]
  have hEfinal : E u ≤ H * w b * R + (3*K+H*(1+3*K)) *
      ∑ j ∈ Finset.Ioc a b, w j * r j := by
    have h₁ := mul_le_mul_of_nonneg_left heR hK
    rw [hEell, zero_add] at he0
    nlinarith only [hEsum, he0, hfE, hinit', hEδ, h₁]
  refine ⟨hMfinal.trans ?_, hEfinal.trans ?_⟩
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hK, hH, mul_nonneg hH hK])
        (oscillationScaled_nonneg _ _ _)
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [hK, hH]) hmR0
  · apply add_le_add
    · have hHC : H ≤ C := by
        dsimp [C]
        nlinarith only [hK, hH, mul_nonneg hH hK]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHC (hw b)) hR
    · exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hH]) heR0

end AZCondensed.Local.OneCube
