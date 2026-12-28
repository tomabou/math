import GMP.Tour.History.Memory
import GMP.Tour.Transition

/-!
# Reading or joining completed dyadic intervals
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

def cross (a : Store) (i bits : ℕ) (rev : Bool) (x : ℕ) :=
  borrow a i fun _ p =>
    branch (ret rev) (fun _ => travel p.2 bits x) (fun _ => travel p.1 bits x)

def join (a : Store) (i j L bits : ℕ) :=
  borrow a i fun b x => borrow b j fun _ y => compose x y L bits

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {i j L bits x : E → ℕ}
    {rev : E → Bool}

theorem checkedCross (hi : View F i) (ht : View F bits) (hr : View F rev) (hx : View F x) :
    Checked F (fun z : E × Store => keep z (cross z.2 (i z.1) (bits z.1) (rev z.1) (x z.1))) := by
  unfold cross
  apply checkedBorrow (f := fun z _ p =>
    branch (ret (rev z)) (fun _ => travel p.2 (bits z) (x z))
      (fun _ => travel p.1 (bits z) (x z))) hi
  apply branchKeep
  · exact .value .bit (.comp (.fst .arg) hr)
  · exact checkedTravel (.snd (.snd (.snd .arg))) (.comp (.fst .arg) ht) (.comp (.fst .arg) hx)
  exact checkedTravel (.fst (.snd (.snd .arg))) (.comp (.fst .arg) ht) (.comp (.fst .arg) hx)

private theorem double {f : E → Atlas → Atlas → Run Atlas}
    (hi : View F i) (hj : View F j)
    (pair : Checked F (fun z : (E × Atlas) × Store × Atlas =>
      keep z (f z.1.1 z.1.2 z.2.2))) :
    Checked F (fun z : E × Store => keep z
      (borrow z.2 (i z.1) (fun b x => borrow b (j z.1) (fun _ y => f z.1 x y)))) := by
  have readB := checkedBorrow (E := E × Atlas) (f := fun z _ y => f z.1 z.2 y)
    (.comp (.fst .arg) hj) pair
  have mv : Move F (fun z : E × Store × Atlas => ((z.1,z.2.2),z.2.1)) := by certify_cost
  have back : Move F (fun z : ((E × Atlas) × Store) × Atlas =>
      ((z.1.1.1,z.1.2,z.1.1.2),z.2)) := by certify_cost
  exact checkedBorrow (f := fun z b x => borrow b (j z) (fun _ y => f z x y)) hi (.input mv (.output readB back))

theorem checkedJoin (hi : View F i) (hj : View F j) (hl : View F L) (ht : View F bits) :
    Checked F (fun z : E × Store => keep z (join z.2 (i z.1) (j z.1) (L z.1) (bits z.1))) := by
  have pair := checkedCompose (E := (E × Atlas) × Store × Atlas)
    (.snd (.fst .arg)) (.snd (.snd .arg)) (.comp (.fst (.fst .arg)) hl)
    (.comp (.fst (.fst .arg)) ht)
  exact double (f := fun z a b => compose a b (L z) (bits z)) hi hj pair

end Syntax

variable {a : Store} {L bits i j x : ℕ} {r s t : ℕ → ℕ}

theorem cross_spec (hi : i < a.size) (h : Maps L r s (entry a i))
    (small : (entry a i).1.size ≤ 2^bits) (hx : x < L)
    (hr : r x < L) (rev : Bool) :
    let z := cross a i bits rev (if rev then s x else r x)
    z.1 = (if rev then r x else s x) ∧ z.2 ≤ 35+12*bits := by
  obtain ⟨f,g,m,eq⟩ := h
  have size := m.size
  cases rev with
  | false =>
    obtain ⟨same,c⟩ := travel_spec m.forward small hr
    simp only [cross,borrow_eq _ _ _ hi,branch,ret,Bool.false_eq_true,ite_false,same,eq _ hx]
    exact ⟨trivial,by omega⟩
  | true =>
    obtain ⟨same,c⟩ := travel_spec m.backward (size ▸ small) (m.perm.forward _ hr)
    simp only [cross,borrow_eq _ _ _ hi,branch,ret,ite_true,eq _ hx,same,m.perm.left _ hr]
    exact ⟨trivial,by omega⟩

theorem join_eq (hi : i < a.size) (hj : j < a.size) (ne : i ≠ j) :
    let z := compose (entry a i) (entry a j) L bits
    join a i j L bits = (z.1,z.2+46) := by
  have lt : j < (a.setIfInBounds i empty).size := by simpa
  have same : entry (a.setIfInBounds i empty) j = entry a j := by simp [entry,ne]
  simp only [join,borrow_eq _ _ _ hi,borrow_eq _ _ _ lt,same,Nat.add_assoc]

private theorem joined {z : Run Atlas} {n : ℕ}
    (spec : Maps L r t z.1 ∧ z.1.1.size = n ∧ z.2 ≤ 34+91*n+bits*(84+96*n)) :
    let w := (z.1,z.2+46)
    Maps L r t w.1 ∧ w.1.1.size = n ∧ w.2 ≤ 80+91*n+bits*(84+96*n) := by
  refine ⟨spec.1,spec.2.1,?_⟩
  have := spec.2.2
  dsimp only
  omega

theorem join_spec (hi : i < a.size) (hj : j < a.size) (ne : i ≠ j)
    (h : Maps L r s (entry a i)) (k : Maps L s t (entry a j))
    (sa : (entry a i).1.size ≤ 2^bits) (sb : (entry a j).1.size ≤ 2^bits)
    (small : L ≤ 2^bits) :
    let z := join a i j L bits
    let n := (entry a i).1.size+(entry a j).1.size
    Maps L r t z.1 ∧ z.1.1.size = n ∧ z.2 ≤ 80+91*n+bits*(84+96*n) := by
  rw [join_eq hi hj ne]
  exact joined (z := compose (entry a i) (entry a j) L bits) (h.compose k sa sb small)

end GMP.Tour.History
