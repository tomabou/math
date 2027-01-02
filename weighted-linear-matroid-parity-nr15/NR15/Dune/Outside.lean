import NR15.Tide.Hop
import NR53.TieLabMidRoots
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dune

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n} {w : Look A z P}
  {ι : Type*} {T : ι → ℝ}


structure Static (q : Fin n → Y) (f : Mem Bool) (z : Cabinet F) (A : Hubs B H) : Prop where
  partition : Partitioned q A
  scope : ∀ i j, q i = q j → f i.val = f j.val
  asleep : ∀ i j, q i = q j → f i.val = false → (printed z).2.1 i.val = (printed z).2.1 j.val
  source : ∀ i : Fin n, f i.val = false → (printed z).2.2.2 i.val = 0

structure Placed (q : Fin n → Y) (f : Mem Bool) (z : Cabinet F)
    (A : Hubs B H) (P : H → FamilyOut F (Fin n)) : Prop extends Static q f z A where
  stacked : Stacked A z P

namespace Placed
variable (u : Placed q f z A P)
include u

theorem length : (printed z).1.1 = n := u.stacked.root.data.length

theorem pin : q (A.hub (A.ofAxis i)) = q i :=
  u.partition.homogeneous _ _ (A.own _)

theorem group (s : k < (printed z).1.1) :
    f ((printed z).2.1 k) = f k := by
  let i : Fin n := ⟨k,s.trans_eq u.length⟩
  have e : (printed z).2.1 k = (A.hub (A.ofAxis i)).val := u.stacked.root.data.hub i
  rw [e]
  exact u.scope _ _ (u.pin (i:=i))

theorem zero (d : f i.val = false ∨ f j.val = false) : B.B i j = 0 := by
  by_contra t
  have e := u.partition.sparse i j t
  have b : f i.val = false := d.elim id (fun w => (u.scope _ _ e).trans w)
  have p := u.asleep i j e b
  have a : A.hub (A.ofAxis i) = A.hub (A.ofAxis j) :=
    Fin.ext ((u.stacked.root.data.hub i).symm.trans (p.trans (u.stacked.root.data.hub j)))
  exact t (u.stacked.clean _ _ (by simpa only [A.own] using congrArg A.ofAxis a))

theorem dead (s : k < (printed z).1.1) (t : l < (printed z).1.1)
    (d : f k = false ∨ f l = false) : edge (printed z) k l = 0 :=
  (u.stacked.root.data.mat ⟨k,s.trans_eq u.length⟩ ⟨l,t.trans_eq u.length⟩).trans (u.zero d)

theorem shape : Islet.Shape (printed z) f :=
  let a := Scan.sound u.stacked.root.data
  ⟨a.valid,a.names,fun _ t => u.group t⟩

theorem safe : Safe (printed z) f := by
  refine ⟨u.shape,?_⟩
  intro k r l s e
  have p : k < (printed z).1.2 := r
  have a := p.trans_le u.shape.width
  have b : l < (printed z).1.1 := s
  by_cases g : f k = true ∧ f l = true
  · have y := Islet.names_same (x:=printed z) (f:=f) (i:=k) ⟨a,g.1⟩ (Islet.main (printed z) f)
    have m := Islet.names_same (x:=printed z) (f:=f) (i:=l) ⟨b,g.2⟩ (Islet.main (printed z) f)
    exact Loom.clean_of u.stacked.root.data u.stacked.clean _ r _ s (y.symm.trans (e.trans m))
  have t := u.dead a b (by cases x : f k <;> cases y : f l <;> simp_all only [Bool.true_eq_false, and_self, or_self, or_true, true_or, not_true_eq_false])
  rwa [edge,ite_eq_left p] at t

end Placed


end NR15.Dune
