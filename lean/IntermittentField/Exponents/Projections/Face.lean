module

public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import AnomalousScaling.Prelim.HomogDet.Besov
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Face averages of cubes (the face form of `P_n∇f`)

`cubeFaceGrad c n f = P_n∇f` on `cube c n` is the Fubini form of `|Q|⁻¹∫_{∂Q} f n_Q dS` used by
`inviscidCellMatrix` (`inviscidCellMatrix_apply`). We prove translation invariance, the shift
lemma, `P_n∇g` = cube average of `∇g` for `g ∈ C¹` (FTC along a coordinate, then Fubini) and
that face data at depth `K` determine `P_k∇` for `k ≤ K`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

theorem integrableOn_cube {c : Vec d} {n : ℤ} {f : Vec d → ℝ} (hf : Continuous f) :
    IntegrableOn f (cube c n) volume := by
  refine (hf.integrableOn_Icc (a := fun i ↦ c i - (3 : ℝ) ^ n / 2)
    (b := fun i ↦ c i + (3 : ℝ) ^ n / 2)).mono_set ?_
  rw [TwoLevel.chain_cube_eq_pi]
  exact fun x hx ↦ ⟨fun i ↦ (hx i trivial).1.le, fun i ↦ (hx i trivial).2.le⟩

theorem continuous_inviscidSolution [NeZero d] (m : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    Continuous (inviscidSolution m ξ ω) := by
  classical
  rw [inviscidSolution]
  split_ifs with h
  · exact (Classical.choose_spec h).1.1
  · unfold vecDot
    fun_prop

theorem inviscidCellMatrix_apply [NeZero d] (m : ℤ) (c : Vec d) (n : ℤ) (ω : ℤ → ShellField d)
    (a k : Fin d) :
    inviscidCellMatrix m c n ω a k =
      cubeFaceGrad c n (inviscidSolution m (Pi.single k 1) ω) a := by
  have hc := continuous_inviscidSolution m (Pi.single k 1) ω
  have hi : ∀ s, IntegrableOn (fun x ↦ inviscidSolution m (Pi.single k 1) ω (Function.update x a s))
      (cube c n) volume := fun s ↦ integrableOn_cube (hc.comp (by fun_prop))
  simp only [inviscidCellMatrix, cubeFaceGrad, cubeFaceAvg, volumeAverage, Matrix.of_apply]
  rw [integral_sub (hi _) (hi _), mul_sub, mul_sub]

theorem cubeAverage_eq_volumeAverage_cube (R : TriadicCube d) (f : Vec d → ℝ) :
    cubeAverage R f = volumeAverage (cube (latticePt R.scale R.index) R.scale) f := by
  unfold latticePt
  rw [← openCubeSet_eq_cube, volumeAverage, volume_openCubeSet_toReal, cubeAverage,
    volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

theorem volumeAverage_vadd (v : Vec d) (U : Set (Vec d)) (h : Vec d → ℝ) :
    volumeAverage (v +ᵥ U) h = volumeAverage U fun x ↦ h (v + x) := by
  rw [volumeAverage, volumeAverage, measure_vadd, ← Set.image_vadd]
  congr 1
  exact (measurePreserving_add_left volume v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) h U

theorem cubeFaceAvg_add (v c : Vec d) (n : ℤ) (a : Fin d) (s : ℝ) (f : Vec d → ℝ) :
    cubeFaceAvg (v + c) n a s f =
      volumeAverage (cube c n) fun y ↦ f (Function.update (v + y) a s) := by
  rw [cubeFaceAvg, show cube (v + c) n = v +ᵥ cube c n from (vadd_vadd v c _).symm,
    volumeAverage_vadd]

/-- Translation of the function moves the cube. -/
theorem cubeFaceGrad_translate (x c : Vec d) (n : ℤ) (f : Vec d → ℝ) :
    cubeFaceGrad c n (fun y ↦ f (x + y)) = cubeFaceGrad (x + c) n f := by
  have h : ∀ (a : Fin d) (s : ℝ),
      cubeFaceAvg (x + c) n a (x a + s) f = cubeFaceAvg c n a s fun y ↦ f (x + y) := by
    intro a s
    rw [cubeFaceAvg_add, cubeFaceAvg]
    congr 1
    ext y
    congr 1
    ext b
    by_cases hb : b = a <;> simp [Function.update, hb]
  funext a
  simp only [cubeFaceGrad, Pi.add_apply, add_assoc, ← h a, add_sub_assoc]

/-- The face average does not depend on the coordinate `a` of the centre. -/
theorem cubeFaceAvg_shift (c : Vec d) (n : ℤ) (a : Fin d) (s t : ℝ) (f : Vec d → ℝ) :
    cubeFaceAvg (c + t • Pi.single a 1) n a s f = cubeFaceAvg c n a s f := by
  rw [add_comm, cubeFaceAvg_add, cubeFaceAvg]
  congr 1
  ext y
  congr 1
  ext b
  by_cases hb : b = a <;> simp [Function.update, hb]

theorem cubeFaceAvg_sub {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : Vec d) (n : ℤ) (a : Fin d) (s : ℝ) :
    cubeFaceAvg c n a s (fun x ↦ f x - g x) = cubeFaceAvg c n a s f - cubeFaceAvg c n a s g := by
  have hu : ∀ {h : Vec d → ℝ}, Continuous h →
      IntegrableOn (fun x ↦ h (Function.update x a s)) (cube c n) volume := fun hh ↦
    integrableOn_cube (hh.comp (by fun_prop))
  simp only [cubeFaceAvg, volumeAverage, ← mul_sub, integral_sub (hu hf) (hu hg)]

theorem cubeFaceGrad_sub {f g : Vec d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (c : Vec d) (n : ℤ) :
    cubeFaceGrad c n (fun x ↦ f x - g x) = cubeFaceGrad c n f - cubeFaceGrad c n g := by
  funext a
  simp only [cubeFaceGrad, cubeFaceAvg_sub hf hg, Pi.sub_apply]
  ring

/-- The two `a`-faces of a descendant `R` of `Q` lie on the depth-`K` grid planes of `Q` and
inside the `a`-range of `Q`. -/
private theorem face_mem_grid {Q R : TriadicCube d} {k K : ℕ} (hK : k ≤ K)
    (hR : R ∈ descendantsAtDepth Q k) (a : Fin d) (σ : ℝ) (hσ : σ = 1 / 2 ∨ σ = -(1 / 2)) :
    (∃ z : ℤ, latticePt R.scale R.index a + σ * (3 : ℝ) ^ R.scale =
        (3 : ℝ) ^ (Q.scale - K) * (z + 1 / 2)) ∧
      latticePt R.scale R.index a + σ * (3 : ℝ) ^ R.scale ∈
        Set.Icc (latticePt Q.scale Q.index a - (3 : ℝ) ^ Q.scale / 2)
          (latticePt Q.scale Q.index a + (3 : ℝ) ^ Q.scale / 2) := by
  have hsc := scale_eq_sub_of_mem_descendantsAtDepth hR
  have hcR : ∀ P : TriadicCube d,
      latticePt P.scale P.index a = (P.index a : ℝ) * (3 : ℝ) ^ P.scale := by
    intro P
    simp [latticePt, mul_comm]
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ : Odd (3 ^ (K - k)) := Odd.pow (by decide)
    have hp : (3 : ℝ) ^ (K - k) = 2 * q + 1 := by exact_mod_cast hq
    have hpow : (3 : ℝ) ^ R.scale = (3 : ℝ) ^ (Q.scale - K) * (3 : ℝ) ^ (K - k) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hsc]
      congr 1
      push_cast [Nat.cast_sub hK]
      ring
    rcases hσ with rfl | rfl
    · refine ⟨R.index a * 3 ^ (K - k) + q, ?_⟩
      rw [hcR, hpow]
      push_cast
      rw [hp]
      ring
    · refine ⟨R.index a * 3 ^ (K - k) - q - 1, ?_⟩
      rw [hcR, hpow]
      push_cast
      rw [hp]
      ring
  · have hsub := cubeSet_subset_of_mem_descendantsAtDepth hR
    have hL : (0 : ℝ) < (3 : ℝ) ^ R.scale := zpow_pos (by norm_num) _
    set lo : Vec d := fun b ↦ ((R.index b : ℝ) - 1 / 2) * (3 : ℝ) ^ R.scale with hlo
    have hloR : lo ∈ cubeSet R := fun b ↦ ⟨le_rfl, by simp only [hlo, cubeScaleFactor]; nlinarith⟩
    have hloQ := hsub hloR a
    have hhi : ((R.index a : ℝ) + 1 / 2) * (3 : ℝ) ^ R.scale ≤
        ((Q.index a : ℝ) + 1 / 2) * cubeScaleFactor Q := by
      refine le_of_not_gt fun hlt ↦ ?_
      have hx : Function.update lo a (((Q.index a : ℝ) + 1 / 2) * cubeScaleFactor Q) ∈
          cubeSet R := by
        intro b
        by_cases hb : b = a
        · subst hb
          simp only [Function.update_self]
          exact ⟨hloQ.2.le.trans' le_rfl, hlt⟩
        · simp only [Function.update_of_ne hb, hlo, cubeScaleFactor]
          constructor
          · exact le_rfl
          · nlinarith
      have := (hsub hx a).2
      simp at this
    rw [hcR R, hcR Q]
    simp only [cubeScaleFactor, hlo] at hloQ hhi
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [hloQ.1]

/-- Face data at depth `K` forces `P_k∇φ = 0` for `k ≤ K`: the face average over a cube is the
mean of the face averages over its depth-`K` subcubes. The hypothesis is only needed on the
depth-`K` grid planes inside the `a`-range of `Q`. -/
theorem cubeFaceGrad_eq_zero_of_faceAvg {Q R : TriadicCube d} {k K : ℕ} (hK : k ≤ K)
    (hR : R ∈ descendantsAtDepth Q k) {φ : Vec d → ℝ} (hφ : Continuous φ)
    (h : ∀ R' ∈ descendantsAtDepth Q K, ∀ (a : Fin d) (s : ℝ),
      (∃ z : ℤ, s = (3 : ℝ) ^ (Q.scale - K) * (z + 1 / 2)) →
      s ∈ Set.Icc (latticePt Q.scale Q.index a - (3 : ℝ) ^ Q.scale / 2)
        (latticePt Q.scale Q.index a + (3 : ℝ) ^ Q.scale / 2) →
      cubeFaceAvg (latticePt R'.scale R'.index) R'.scale a s φ = 0) :
    cubeFaceGrad (latticePt R.scale R.index) R.scale φ = 0 := by
  have hface : ∀ (a : Fin d) (σ : ℝ), (σ = 1 / 2 ∨ σ = -(1 / 2)) →
      cubeFaceAvg (latticePt R.scale R.index) R.scale a
        (latticePt R.scale R.index a + σ * (3 : ℝ) ^ R.scale) φ = 0 := by
    intro a σ hσ
    obtain ⟨hz, hI⟩ := face_mem_grid hK hR a σ hσ
    set s := latticePt R.scale R.index a + σ * (3 : ℝ) ^ R.scale
    have hint : IntegrableOn (fun x ↦ φ (Function.update x a s)) (cubeSet R) volume := by
      rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
      exact integrableOn_cube (hφ.comp (by fun_prop))
    change volumeAverage _ (fun x ↦ φ (Function.update x a s)) = 0
    rw [← cubeAverage_eq_volumeAverage_cube,
      cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn R (K - k) _ hint,
      descendantsAverage, Finset.sum_eq_zero, mul_zero]
    intro R' hR'
    have hR'Q : R' ∈ descendantsAtDepth Q K := by
      simpa [Nat.add_sub_cancel' hK] using mem_descendantsAtDepth_add hR hR'
    rw [cubeAverage_eq_volumeAverage_cube]
    exact h R' hR'Q a s hz hI
  funext a
  have h₁ := hface a (1 / 2) (Or.inl rfl)
  have h₂ := hface a (-(1 / 2)) (Or.inr rfl)
  simp only [cubeFaceGrad, Pi.zero_apply]
  rw [show latticePt R.scale R.index a + (3 : ℝ) ^ R.scale / 2 =
      latticePt R.scale R.index a + 1 / 2 * (3 : ℝ) ^ R.scale by ring, h₁,
    show latticePt R.scale R.index a - (3 : ℝ) ^ R.scale / 2 =
      latticePt R.scale R.index a + -(1 / 2) * (3 : ℝ) ^ R.scale by ring, h₂]
  simp

/-- Fubini over a cube, splitting off the coordinate `a`. -/
theorem setIntegral_cube_succAbove {m : ℕ} (c : Vec (m + 1)) (n : ℤ) (a : Fin (m + 1))
    {F : Vec (m + 1) → ℝ} (hF : IntegrableOn F (cube c n) volume) :
    ∫ x in cube c n, F x = ∫ y in cube (fun j ↦ c (a.succAbove j)) n,
      ∫ t in Set.Ioo (c a - (3 : ℝ) ^ n / 2) (c a + (3 : ℝ) ^ n / 2), F (Fin.insertNth a t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) a
  have hmp : MeasurePreserving e.symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) a).symm e
  have hpre : e.symm ⁻¹' cube c n = Set.Ioo (c a - (3 : ℝ) ^ n / 2) (c a + (3 : ℝ) ^ n / 2) ×ˢ
      cube (fun j ↦ c (a.succAbove j)) n := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, TwoLevel.chain_cube_eq_pi, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.forall_iff_succAbove a,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hI : IntegrableOn (F ∘ e.symm) (e.symm ⁻¹' cube c n) volume :=
    (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hF
  rw [hpre] at hI
  rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding F (cube c n), hpre]
  have hI' := hI.swap
  exact (setIntegral_prod_swap _ _ fun z ↦ F (e.symm z)).symm.trans (setIntegral_prod _ hI')

/-- FTC along the coordinate `a`, then Fubini: the face form of `P_n∇g` is the cube average of
`∂_a g` for `g ∈ C¹`. The right side is the `grad` field of
`H1Function.ofContDiffOnIsOpenBoundedConvexDomain` (definitionally). -/
theorem cubeFaceGrad_eq_average_grad (c : Vec d) (n : ℤ) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) :
    cubeFaceGrad c n g =
      fun a ↦ volumeAverage (cube c n) fun x ↦ fderiv ℝ g x (Pi.single a 1) := by
  funext a
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := a.pos; omega⟩
  have hL0 : 0 < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hAB : (c a + (3 : ℝ) ^ n / 2) - (c a - (3 : ℝ) ^ n / 2) = (3 : ℝ) ^ n := by ring
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous fun x ↦ fderiv ℝ g x (Pi.single a 1) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hu : ∀ s, IntegrableOn (fun x ↦ g (Function.update x a s)) (cube c n) volume :=
    fun s ↦ integrableOn_cube (hgc.comp (by fun_prop))
  have hψ : IntegrableOn (fun x ↦ g (Function.update x a (c a + (3 : ℝ) ^ n / 2)) -
      g (Function.update x a (c a - (3 : ℝ) ^ n / 2))) (cube c n) volume := (hu _).sub (hu _)
  -- the face integrals
  have hface : ∫ x in cube c n, (g (Function.update x a (c a + (3 : ℝ) ^ n / 2)) -
      g (Function.update x a (c a - (3 : ℝ) ^ n / 2))) =
      (3 : ℝ) ^ n * ∫ x in cube c n, fderiv ℝ g x (Pi.single a 1) := by
    have hD : ∀ y : Fin m → ℝ, ∫ t in Set.Ioo (c a - (3 : ℝ) ^ n / 2) (c a + (3 : ℝ) ^ n / 2),
        fderiv ℝ g (Fin.insertNth a t y) (Pi.single a 1) =
        g (Fin.insertNth a (c a + (3 : ℝ) ^ n / 2) y) -
          g (Fin.insertNth a (c a - (3 : ℝ) ^ n / 2) y) := by
      intro y
      have hins : ∀ t : ℝ, (Fin.insertNth a t y : Vec (m + 1)) =
          Function.update (Fin.insertNth a (0 : ℝ) y) a t := fun t ↦ by
        rw [Fin.update_insertNth]
      have hfun : (fun t : ℝ ↦ g (Fin.insertNth a t y)) =
          g ∘ Function.update (Fin.insertNth a (0 : ℝ) y) a := funext fun t ↦ congrArg g (hins t)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ g (Fin.insertNth a t y))
        (fun t _ ↦ ?_) ?_
      · rw [hfun, hins t]
        exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_update (Fin.insertNth a (0 : ℝ) y) a t)
      · have : (fun t : ℝ ↦ fderiv ℝ g (Fin.insertNth a t y : Vec (m + 1)) (Pi.single a 1)) =
            (fun x ↦ fderiv ℝ g x (Pi.single a 1)) ∘
              Function.update (Fin.insertNth a (0 : ℝ) y) a :=
          funext fun t ↦ by rw [Function.comp_apply, hins t]
        rw [this]
        exact (hdc.comp (by fun_prop)).intervalIntegrable _ _
    rw [setIntegral_cube_succAbove c n a hψ,
      setIntegral_cube_succAbove c n a (integrableOn_cube hdc)]
    simp only [Fin.update_insertNth, hD, setIntegral_const, Real.volume_real_Ioo, hAB, smul_eq_mul,
      integral_const_mul, max_eq_left hL0.le]
  simp only [cubeFaceGrad, cubeFaceAvg, volumeAverage]
  rw [← mul_sub, ← integral_sub (hu _) (hu _), hface]
  field_simp

end

end IntermittentField
