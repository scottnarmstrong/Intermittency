module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.Shared.Subdivision
public import AnomalousScaling.Root.Defs.Canonical
import AnomalousScaling.Prelim.Perturb.Discounts
import AnomalousScaling.Prelim.Perturb.FamilySummable
import AnomalousScaling.Prelim.Perturb.SubcubeBudget

/-!
# The weighted families of a window and their errors `ℰ^{◇,s}_V(b,σ)`

AZ `sections/07-root.tex:225-227`: the error `ℰ^{◇,s}_V(b,σ)` is the error `ℰ_𝒜` of the family
`𝒜^◇_V` with the weights `(1-3^{-2s}) 3^{-2s(c-l)}`, `l ≤ c^◇`. The families `𝒜^pl_V` and `𝒜^+_V`
are finite and closed under subdivision (`07:268`); for the latter we use that the triadic
subcubes of a rotated cube do not depend on the way the cube is written
(`rootNear_triadicSubcubes_subset`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions.ShellField
open scoped ENNReal Pointwise

namespace AnomalousScaling.Root

variable {d : ℕ}

/-! ### The family and its weights -/

/-- The cubes `R(x + □_l)` of the family `𝒜^◇_V` at the scale `l`. -/
@[expose] def Window.cubeFamily (V : Window d) (F : Flavor) : ℤ → Set (Set (Vec d)) :=
  fun l ↦ (fun x ↦ rotCube (V.rot : Mat d) x l) '' V.family F l

/-- The weights `(1-3^{-2s}) 3^{-2s(c-l)}` at the scales `l ≤ c^◇`. -/
@[expose] noncomputable def Window.errorWeight (V : Window d) (F : Flavor) (s : ℝ) : ℤ → ℝ :=
  fun l ↦ if l ≤ F.top V.scale then
    (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((V.scale - l : ℤ) : ℝ)) else 0

/-- `ℰ^{◇,s}_V(b,σ)` (`07:225`). -/
@[expose] noncomputable def Window.error (V : Window d) (F : Flavor) (s : ℝ) (b : CoeffField d)
    (σ : ℝ) : ℝ :=
  familyError (V.cubeFamily F) (V.errorWeight F s) b σ

theorem Window.top_le (V : Window d) (F : Flavor) : F.top V.scale ≤ V.scale + 2 := by
  cases F <;> simp only [Flavor.top] <;> lia

theorem Window.le_top_of_mem_family {V : Window d} {F : Flavor} {l : ℤ} {x : Vec d}
    (hx : x ∈ V.family F l) : l ≤ F.top V.scale := by
  cases F <;> exact hx.1

theorem Window.finite_family [NeZero d] (V : Window d) (F : Flavor) (l : ℤ) :
    (V.family F l).Finite := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  obtain ⟨o, ho⟩ : ∃ o : Vec d, ∀ x ∈ V.family F l,
      ∃ z : Fin d → ℤ, x = o + (3 : ℝ) ^ l • fun i ↦ (z i : ℝ) := by
    cases F
    case cor => exact ⟨V.centre, fun x ⟨_, z, _, h⟩ ↦ ⟨z, h⟩⟩
    all_goals exact ⟨0, fun x ⟨_, ⟨z, h⟩, _⟩ ↦ ⟨z, by rw [h, zero_add]⟩⟩
  set ρ : ℝ := (rho2 d + 9) * Real.sqrt d * (3 : ℝ) ^ V.scale + Real.sqrt d * (3 : ℝ) ^ V.scale +
    vecNorm V.centre + vecNorm o with hρ
  have hbd : ∀ x ∈ V.family F l, ∀ i, |x i - o i| ≤ ρ := by
    intro x hx i
    have hxc : x ∈ cube x l := rootNear_mem_cube_iff.2 fun j ↦ by simpa using half_pos h3
    obtain ⟨w, ⟨w', hw', rfl⟩, hlt⟩ := V.rotCube_family_subset hx ⟨x, hxc, rfl⟩
    have hR : (V.rot : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := V.rot.2
    rw [show matVecMul (V.rot : Mat d) x - matVecMul (V.rot : Mat d) w' =
      matVecMul (V.rot : Mat d) (x - w') from (Matrix.mulVec_sub _ _ _).symm,
      vecNorm_matVecMul_orthogonal hR] at hlt
    have h1 : |x i - w' i| ≤ vecNorm (x - w') :=
      (norm_le_pi_norm (x - w') i).trans (norm_vec_le_vecNorm _)
    have h2 : |w' i - V.centre i| ≤ Real.sqrt d * (3 : ℝ) ^ V.scale := by
      have hd1 : (1 : ℝ) ≤ Real.sqrt d :=
        Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_neZero d)
      have hc := rootNear_mem_cube_iff.1 hw' i
      have h0 : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
      exact (hc.le.trans (half_le_self h0.le)).trans (le_mul_of_one_le_left h0.le hd1)
    have h4 : ∀ v : Vec d, |v i| ≤ vecNorm v := fun v ↦
      (norm_le_pi_norm v i).trans (norm_vec_le_vecNorm v)
    have h5 := abs_sub_le (x i) (w' i) (o i)
    have h6 := abs_sub_le (w' i) (V.centre i) (o i)
    have h7 := abs_sub (V.centre i) (o i)
    rw [hρ]
    linarith only [h1, h2, h5, h6, h7, hlt, h4 V.centre, h4 o]
  obtain ⟨N, hN⟩ := exists_nat_ge (ρ / (3 : ℝ) ^ l)
  refine ((Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-(N : ℤ)) N).image
    fun z : Fin d → ℤ ↦ o + (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)).subset fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := ho x hx
  refine ⟨z, fun i _ ↦ ?_, rfl⟩
  have h := hbd _ hx i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
    abs_of_pos h3] at h
  have h' : |(z i : ℝ)| ≤ N := by
    refine le_trans ?_ hN
    rwa [le_div_iff₀ h3, mul_comm]
  exact abs_le.1 (by exact_mod_cast h')

theorem Window.errorWeight_summable (V : Window d) (F : Flavor) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) :
    (∀ l, 0 ≤ V.errorWeight F s l) ∧ Summable (V.errorWeight F s) ∧
      ∑' l, V.errorWeight F s l ≤ 2 := by
  have h1 : 0 ≤ 1 - (3 : ℝ) ^ (-(2 * s)) :=
    sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hs]))
  have h0 : ∀ l, 0 ≤ V.errorWeight F s l := fun l ↦ by
    unfold Window.errorWeight
    split_ifs
    · exact mul_nonneg h1 (Real.rpow_nonneg zero_le_three _)
    · exact le_rfl
  obtain ⟨hsum, htsum⟩ := perturb_discount_mass hs hs' V.scale
    (fun l ↦ (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((V.scale - l : ℤ) : ℝ)))
    fun _ _ ↦ rfl
  have hle : ∀ l, V.errorWeight F s l ≤ if l ≤ V.scale + 2 then
      (1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * ((V.scale - l : ℤ) : ℝ)) else 0 := by
    intro l
    unfold Window.errorWeight
    by_cases hl : l ≤ F.top V.scale
    · rw [ite_eq_left hl, ite_eq_left (hl.trans (V.top_le F))]
    · rw [ite_eq_right hl]
      split_ifs
      · exact mul_nonneg h1 (Real.rpow_nonneg zero_le_three _)
      · exact le_rfl
  have hs'' := Summable.of_nonneg_of_le h0 hle hsum
  exact ⟨h0, hs'', (hs''.tsum_le_tsum hle hsum).trans htsum⟩

theorem Window.isWeightedFamily [NeZero d] (V : Window d) (F : Flavor) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) : IsWeightedFamily (V.cubeFamily F) (V.errorWeight F s) := by
  obtain ⟨h0, hsum, -⟩ := V.errorWeight_summable F hs hs'
  refine ⟨⟨F.top V.scale, fun k hk ↦ ⟨?_, ite_eq_right (not_le.2 hk)⟩⟩,
    fun k ↦ (V.finite_family F k).image _, ?_, h0, hsum⟩
  · refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_)
    exact (not_le.2 hk) (Window.le_top_of_mem_family hx)
  · rintro k _ ⟨x, _, rfl⟩
    exact ⟨V.rot, V.rot.2, x, rfl⟩

/-- `𝒜^pl_V` and `𝒜^+_V` are closed under subdivision (`07:268`). -/
theorem Window.isSubdivisionClosed (V : Window d) {F : Flavor} (hF : F ≠ .cor) :
    IsSubdivisionClosed (V.cubeFamily F) := by
  rintro k R hR x ⟨x₀, hx₀, he⟩ k' hk' Q hQ
  obtain ⟨z, hz, rfl⟩ := rootNear_triadicSubcubes_subset hR V.rot.2 he.symm k' hQ
  refine ⟨_, ?_, rfl⟩
  have hmem : k ≤ F.top V.scale ∧ (∃ n : Fin d → ℤ, x₀ = (3 : ℝ) ^ k • fun i ↦ (n i : ℝ)) ∧
      ∃ w : Fin d → ℤ,
        cube x₀ k ⊆ cube ((3 : ℝ) ^ F.top V.scale • fun i ↦ (w i : ℝ)) (F.top V.scale) ∧
        V.IsNear (rotCube (V.rot : Mat d)
          ((3 : ℝ) ^ F.top V.scale • fun i ↦ (w i : ℝ)) (F.top V.scale)) := by
    cases F
    case cor => exact absurd rfl hF
    all_goals exact hx₀
  obtain ⟨hk, ⟨n, hn⟩, w, hsub, hnear⟩ := hmem
  have hcube : cube (x₀ + (3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) k' ⊆ cube x₀ k := by
    have h := perturb_subcube_subset (1 : Mat d) x₀ hk' hz
    have h1 : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
    simpa only [rotCube, h1, Set.image_id] using h
  have hlat : ∃ n' : Fin d → ℤ, (x₀ + (3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) =
      (3 : ℝ) ^ k' • fun i ↦ (n' i : ℝ) := by
    obtain ⟨m, hm⟩ := Int.le.dest hk'
    refine ⟨fun i ↦ 3 ^ m * n i + z i, funext fun i ↦ ?_⟩
    have h3 : (3 : ℝ) ^ k = (3 : ℝ) ^ k' * (3 : ℝ) ^ m := by
      rw [← hm, zpow_add₀ three_ne_zero, zpow_natCast]
    simp only [hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3]
    push_cast
    ring
  have : x₀ + ((3 : ℝ) ^ k' • fun i ↦ (z i : ℝ)) ∈ V.family F k' := by
    cases F
    case cor => exact absurd rfl hF
    all_goals exact ⟨hk'.trans hk, hlat, w, hcube.trans hsub, hnear⟩
  exact this

/-! ### The canonical error of radius zero is an error of the family -/

/-- The series of `ℰ^{◇,s}_V` converges for a uniformly elliptic field, and the extended
square root of the series of maxima is `ℰ^{◇,s}_V`. -/
theorem Window.ofReal_error [NeZero d] (V : Window d) (F : Flavor) {s : ℝ} (hs : 0 < s)
    (hs' : s ≤ 1 / 32) {U : Set (Vec d)} {b : CoeffField d} (hb : IsUniformlyElliptic U b)
    (hU : ∀ k, ∀ Q ∈ V.cubeFamily F k, Q ⊆ U) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k ↦ V.errorWeight F s k * sSup ((fun Q ↦ coarseJ Q b σ) '' V.cubeFamily F k)) ∧
      ENNReal.ofReal (V.error F s b σ) =
        (ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s))) *
          ∑' n : ℕ, ENNReal.ofReal
              ((3 : ℝ) ^ (-(2 * s) * ((V.scale - (F.top V.scale - n) : ℤ) : ℝ))) *
            ⨆ x ∈ V.family F (F.top V.scale - n),
              ENNReal.ofReal (coarseJ (rotCube (V.rot : Mat d) x (F.top V.scale - n)) b σ)) ^
          (1 / 2 : ℝ) := by
  have hA := V.isWeightedFamily F hs hs'
  have hsum := perturb_familyError_summable hb hA hU hσ
  refine ⟨hsum, ?_⟩
  set M : ℤ → ℝ := fun k ↦ sSup ((fun Q ↦ coarseJ Q b σ) '' V.cubeFamily F k) with hM
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦
    Real.sSup_nonneg fun _ ⟨Q, _, h⟩ ↦ h ▸ coarseJ_nonneg Q b σ
  have hf0 : ∀ k, 0 ≤ V.errorWeight F s k * M k := fun k ↦ mul_nonneg (hA.2.2.2.1 k) (hM0 k)
  have hsup : ∀ k, (⨆ x ∈ V.family F k,
      ENNReal.ofReal (coarseJ (rotCube (V.rot : Mat d) x k) b σ)) = ENNReal.ofReal (M k) := by
    intro k
    have hbdd : BddAbove ((fun Q ↦ coarseJ Q b σ) '' V.cubeFamily F k) :=
      ((hA.2.1 k).image _).bddAbove
    refine le_antisymm (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal
      (le_csSup hbdd ⟨_, ⟨x, hx, rfl⟩, rfl⟩)) ?_
    rcases (V.family F k).eq_empty_or_nonempty with h | h
    · have : M k = 0 := by simp [hM, Window.cubeFamily, h]
      simp [this]
    · have hne : ((fun Q ↦ coarseJ Q b σ) '' V.cubeFamily F k).Nonempty := (h.image _).image _
      obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := hne.csSup_mem ((hA.2.1 k).image _)
      exact le_iSup₂_of_le x hx (ENNReal.ofReal_le_ofReal he.ge)
  have hinj : Function.Injective fun n : ℕ ↦ F.top V.scale - (n : ℤ) := fun m n h ↦ by
    simp only at h
    lia
  have hsupp : Function.support (fun k ↦ ENNReal.ofReal (V.errorWeight F s k * M k)) ⊆
      Set.range fun n : ℕ ↦ F.top V.scale - (n : ℤ) := by
    intro k hk
    have hkt : k ≤ F.top V.scale := by
      by_contra h
      exact hk (by simp [Window.errorWeight, ite_eq_right h])
    exact ⟨(F.top V.scale - k).toNat, by
      simp only [Int.toNat_of_nonneg (sub_nonneg.2 hkt)]
      lia⟩
  have h1 : 0 ≤ 1 - (3 : ℝ) ^ (-(2 * s)) :=
    sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hs]))
  rw [Window.error, familyError, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hf0) (by norm_num),
    ENNReal.ofReal_tsum_of_nonneg hf0 hsum, ← hinj.tsum_eq hsupp, ← ENNReal.tsum_mul_left]
  refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
  have hn : F.top V.scale - (n : ℤ) ≤ F.top V.scale := by lia
  rw [hsup, Window.errorWeight, ite_eq_left hn, ENNReal.ofReal_mul (mul_nonneg h1
    (Real.rpow_nonneg zero_le_three _)), ENNReal.ofReal_mul h1, mul_assoc]

end AnomalousScaling.Root
