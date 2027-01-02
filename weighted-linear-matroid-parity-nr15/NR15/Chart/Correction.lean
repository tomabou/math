import NR15.Chart.Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Wedge NR53.Wedge.Spin.Fold NR53.Phys
variable {q : Fin n → F × F} {xs : List (Slip F (Fin n))}
    {μ : Fin n → Fin n} {i : Fin n} {f : Fin n → F}

def correction (J : Selection p) (W : Fin p → Cell F) (i : Fin p) : Cell F :=
  if i ∈ J then W i else inverse (transpose (W i))

theorem correction_valid (J : Selection p) {W : Fin p → Cell F}
    (h : ∀ i, det2 (W i) ≠ 0) (i : Fin p) : det2 (correction J W i) ≠ 0 := by
  unfold correction
  split
  · exact h _
  have q : det2 (transpose (W i)) ≠ 0 := by rw [det2_transpose]; exact h _
  rw [det2_inverse q]
  exact inv_ne_zero q

theorem right_coord (a : Layout p S n) (q : Fin n → F × F) (x : Fin n → F) :
    rightMix a.peer q x ∘ a.leg =
      plane (transpose ∘ coordinates a q) (x ∘ a.leg) := by
  funext ⟨i,t⟩
  cases t <;> simp [rightMix,Layout.peer_leg,plane,transpose,coordinates,run,add_comm]

theorem left_coord (a : Layout p S n) (q : Fin n → F × F) (x : Fin n → F) :
    leftMix a.peer q x ∘ a.leg = plane (coordinates a q) (x ∘ a.leg) := by
  funext ⟨i,t⟩
  cases t <;> simp [leftMix,Layout.peer_leg,plane,coordinates,run,add_comm]

theorem plane_coeff {W : Fin p → Cell F} (h : ∀ i, det2 (W i) ≠ 0)
    (J : Selection p) (x y : Axis p → F) :
    plane (correction J W) (coeff J (plane (transpose ∘ W) x) y) =
      coeff J x (plane W y) := by
  funext ⟨i,t⟩
  by_cases hi : i ∈ J
  · simp [plane,coeff,correction,hi]
  let P := transpose (W i)
  have nz : det2 P ≠ 0 := by unfold P; rw [det2_transpose]; exact h _
  have e := run_inverse nz (x (i,false)) (x (i,true)) t
  let X := plane (transpose ∘ W) x
  have u : run (inverse (transpose (W i))) (X (i,false)) (X (i,true)) t = x (i,t) := by
    cases t <;> exact e
  have l (M : Cell F) (a b : F) : run M (-a) (-b) t = -run M a b t := by
    cases t <;> simp [run,add_comm]
  simp only [plane,Function.comp_apply,coeff,correction,ite_eq_right hi,l]
  exact congrArg Neg.neg u

theorem mix_units (p : Partners a.peer xs) (z : Fin n → F) :
    units a (leftMix a.peer (totalMix a.peer xs) z) = units a z := by
  funext i
  by_cases hi : i ∈ S
  · let k := a.unit ⟨i,hi⟩
    have s : k ∉ Set.range a.leg := by
      rintro ⟨j,h⟩
      exact a.apart j _ h
    have e := Layout.peer_other s
    have m := mix_one p e
    change totalMix _ _ (a.unit ⟨i,hi⟩) = _ at m
    simp [units,leftMix,hi,m]
  simp [units,hi]

theorem mix_on (q : Fin n → F × F) {z : Fin n → F} (h : On a z) :
    On a (rightMix a.peer q z) := by
  intro i l s
  have k := Layout.peer_other (a:=a) (x:=i)
    (fun ⟨j,e⟩ => l j e.symm)
  simp [rightMix,k,h _ l s]

theorem Balance.mix {U : Change F p} (pp : Partners a.peer xs)
    (h : Balance (rewriteMat A U) J a B) :
    let q := totalMix a.peer xs
    let u := correction_valid J (W:=coordinates a q) (fun i => (det_coord pp i).trans_ne one_ne_zero)
    Balance (rewriteMat A (U.thenUse (axes u))) J a (pairsAt a.peer B q) := by
  intro q u z m
  have e := h _ (mix_on q m)
  rw [rewrite_mul,right_coord] at e
  rw [rewrite_mul,mix_action (peer_invol a),left_coord,mix_units pp]
  let y := B *ᵥ rightMix a.peer q z
  let v := coeff J (plane (transpose ∘ coordinates a q) (z ∘ a.leg)) (y ∘ a.leg)
  have l : coeff J (z ∘ a.leg) (plane (coordinates a q) (y ∘ a.leg)) =
      (axes u).vec v :=
    (plane_coeff (W:=coordinates a q) (fun i => (det_coord pp i).trans_ne one_ne_zero) _ _ _).symm
  rw [show B *ᵥ rightMix a.peer q z = y from rfl,l]
  change A *ᵥ U.vec.symm ((axes u).vec.symm ((axes u).vec v)) + _ = _
  rw [LinearEquiv.symm_apply_apply]; exact e

end NR15.Chart
