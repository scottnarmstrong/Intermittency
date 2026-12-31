module

public import SpontaneousStochasticity.Scale.KilledResolvent

/-! # Triadic scaling of finite killed resolvent iterates -/

public section

namespace SpontaneousStochasticity.Scale

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent ZeroTraceSobolev

variable {d : ℕ} [NeZero d] {gamma : ℝ}

/-- The class identity for a nonempty iterate, proved by applying the single
resolvent identity to the successive product loads. -/
private theorem killedIteratedResolvent_triadic_ae
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (l : ℤ) (c : Vec d) (r : ℝ) (nu : Set.Ioi (0 : ℝ)) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hs : 0 < s := zpow_pos (by norm_num) _
    let ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    let nu' : Set.Ioi (0 : ℝ) :=
      ⟨b * nu, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.property⟩
    let discount (a : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) := ⟨t * a, mul_pos ht a.property⟩
    let data := affineCubePullbackLoad z c r hs
    ∀ (lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube c r))
      (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube c r))),
      (fun y => toL2 (killedIteratedResolvent hgamma j c r nu lam f tail) (z + s • y))
        =ᵐ[volume.restrict (openCube c' r')] fun y =>
          t ^ (tail.length + 1) *
            toL2 (killedIteratedResolvent hgamma j' c' r' nu' (discount lam) (data f)
              (tail.map fun p => (discount p.1, data p.2))) y := by
  intro s b t j' c' r' hs ht nu' discount data lam f tail
  let Q' := openCube c' r'
  let A (y : Vec d) := z + s • y
  have hmap := quasiMeasurePreserving_affine_openCube z c r hs
  have hpull (g : KilledBoundedLoad (openCube c r)) :
      (fun y => g.1 (A y)) =ᵐ[volume.restrict Q'] (data g).1 :=
    (affineCubePullbackLoad_ae z c r hs g).symm
  have step (a : ℝ) (lam : Set.Ioi (0 : ℝ))
      (g : ScalarL2 (openCube c r)) (g' : ScalarL2 Q')
      (hg : (fun y => g (A y)) =ᵐ[volume.restrict Q'] fun y => a * g' y) :
      (fun y => toL2 (killedResolvent hgamma j c r nu.property lam.property.le g) (A y))
        =ᵐ[volume.restrict Q'] fun y =>
          (t * a) * toL2 (killedResolvent hgamma j' c' r' nu'.property
            (discount lam).property.le g') y :=
    killedResolvent_triadic_ae hgamma j z l c r nu.property lam.property.le g a g' hg
  induction tail generalizing lam f with
  | nil =>
    have h := step 1 lam f.1 (data f).1 (by simpa only [one_mul] using hpull f)
    simpa only [killedIteratedResolvent, killedIteratedLoad, List.map_nil, List.length_nil,
      zero_add, pow_one, mul_one] using h
  | cons p tail ih =>
    let tail' := tail.map fun q => (discount q.1, data q.2)
    let u := killedBoundedResolvent hgamma j c r nu p.1
      (killedIteratedLoad hgamma j c r nu p.2 tail)
    let u' := killedBoundedResolvent hgamma j' c' r' nu' (discount p.1)
      (killedIteratedLoad hgamma j' c' r' nu' (data p.2) tail')
    have hu : (fun y => u.1 (A y)) =ᵐ[volume.restrict Q']
        fun y => t ^ (tail.length + 1) * u'.1 y := ih p.1 p.2
    have hg : (fun y => (killedLoadProduct f u).1 (A y)) =ᵐ[volume.restrict Q']
        fun y => t ^ (tail.length + 1) * (killedLoadProduct (data f) u').1 y := by
      filter_upwards [hmap.ae (killedLoadMultiplier_ae f u.1),
        killedLoadMultiplier_ae (data f) u'.1, hpull f, hu] with y hL hR hf hy
      change (killedLoadProduct f u).1 (A y) = f.1 (A y) * u.1 (A y) at hL
      change (killedLoadProduct (data f) u').1 y = (data f).1 y * u'.1 y at hR
      rw [hL, hR, hf, hy, mul_left_comm]
    have h := step (t ^ (tail.length + 1)) lam
      (killedLoadProduct f u).1 (killedLoadProduct (data f) u').1 hg
    simpa only [killedIteratedResolvent, killedIteratedLoad, List.map_cons, List.length_cons,
      ← pow_succ'] using h

/-- Each of the finitely many resolvents contributes one factor
`3 ^ ((2 - gamma) * l)`, with every discount and load pulled back. -/
theorem killedIteratedResolventRep_triadic
    (hd : 2 ≤ d) (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (l : ℤ) (c : Vec d) {r : ℝ} (hr : 0 < r)
    (nu lam : Set.Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube c r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube c r))) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let hs : 0 < s := zpow_pos (by norm_num) _
    let hr' : 0 < r' := div_pos hr hs
    let ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
    let nu' : Set.Ioi (0 : ℝ) :=
      ⟨b * nu, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) nu.property⟩
    let discount (a : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) := ⟨t * a, mul_pos ht a.property⟩
    let data := affineCubePullbackLoad z c r hs
    ∀ y : closure (openCube c' r'),
      killedIteratedResolventRep hd hgamma j c hr nu lam f tail (affineClosedCubeMap z c r hs y) =
        (3 : ℝ) ^ ((2 - gamma) * (l : ℝ) * ((tail.length + 1 : ℕ) : ℝ)) *
          killedIteratedResolventRep hd hgamma j' c' hr' nu' (discount lam) (data f)
            (tail.map fun p => (discount p.1, data p.2)) y := by
  intro s b t j' c' r' hs hr' ht nu' discount data
  have hf := killedIteratedResolventRep_spec hd hgamma j c hr nu lam f tail
  have hg := killedIteratedResolventRep_spec hd hgamma j' c' hr' nu' (discount lam) (data f)
    (tail.map fun p => (discount p.1, data p.2))
  have hpow : t ^ (tail.length + 1) =
      (3 : ℝ) ^ ((2 - gamma) * (l : ℝ) * ((tail.length + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) _ _).symm
  rw [← hpow]
  exact affine_closedCube_eq_of_ae z c r hs hf.1 hg.1 hf.2 hg.2
    (killedIteratedResolvent_triadic_ae hgamma j z l c r nu lam f tail)

end SpontaneousStochasticity.Scale
