import NR15.Tier.UbBank
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Page
open NR53 Front Phys Finset NR15.Petal NR15.Small.Screen Vault Classical
variable {F : Type} [Field F] [DecidableEq F] {n a k i j h q : ℕ}
  {x : Vault.Library F} {z : Cabinet F} {ι : Type*} {T : ι → ℝ}
  {A : ι → Vault.Library F}
set_option maxHeartbeats 1000000


theorem header_eq (e : i < extent x) : check (locked x) i = (stack x i).1 := by
  have t : i < size x := by unfold size;omega
  simp only [check,locked,schema,Scope.Seal.copy,ite_eq_left t,bank,tab_in _ _ e,head]

theorem key_eq (t : k < rounds x) (e : i < extent x) :
    list (locked x) i k = key (stack x i) k := by
  have r : extent x*k+i < size x := by
    have g := Flat.valid t e
    unfold size
    rw [Nat.mul_assoc]
    omega
  change (locked x).2.2.1 (extent x*k+i) = _
  simp only [locked,schema,Scope.Seal.copy,ite_eq_left r,bank,Flat.read _ _ t e,entry]

theorem date_eq (x : Library F) :
    Agrees (extent x) (rounds x) (shelf x) (dates (locked x)) := by
  intro k t i e
  have r : 2*extent x*k+i < size x := by
    have g := Flat.valid t e
    unfold size; omega
  change (locked x).2.2.2 (2*extent x*k+i) = _
  simp only [locked,schema,Scope.Seal.copy,ite_eq_left r,bank,Flat.read _ _ t e]

theorem lengths (g : Good n a x z.2) (e : i < n) :
    (column (locked x) i).1 = (stack x i).1 := by
  have l := (g.valid _ e).cap
  simp only [column,header_eq (e.trans_eq g.size.symm),locked_size]
  rw [min_eq_left (show (stack x i).1.2.2 ≤ x.1.2.2 from l)]

theorem valid (g : Good n a x z.2) (e : i < n) :
    Valid n (rounds x) (shelf x) (column (locked x) i) (z.2 i) := by
  have c := g.valid i e
  have l := lengths g e
  refine ⟨?_,?_,?_,?_⟩
  · rw [segments,l];exact c.cap
  · rw [len,l];exact c.length
  · rw [ht,l];exact c.depth
  rw [segments,ht,l]
  exact c.sorted.congr (fun _ t => (key_eq (t.trans_le c.cap)
    (e.trans_eq g.size.symm)).symm) (fun _ _ _ => id)

theorem at_index (g : Good n a x z.2) (e : i < n) (v : j < (z.2 i).2.1) :
    access (dates (locked x)) (column (locked x) i) j = item (z.2 i) j := by
  have c := valid g e
  have t := date_eq x
  rw [g.size] at t
  exact c.sorted.lookup (v.trans_eq c.depth.symm) _ t

end NR15.Chamber.Page
