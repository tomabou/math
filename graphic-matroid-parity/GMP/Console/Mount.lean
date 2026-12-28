import GMP.Console.Focus

/-!
# Reading primed virtual and genuine addresses through one entry routine
-/

namespace GMP.Console

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Queries

variable {V X Y Z W E : Type}

def slot (z : Contact.Shelf × Bool × Commit.Spot) : Axis.Face :=
  (z.2.2.2,Plugs.select z)

def slotCode : Formula Bit slot := by fixed_formula [Plugs.selectCode]

def adjacent (z : Contact.Shelf × Commit.Cell) :=
  (slot (z.1,false,z.2.2.1),slot (z.1,true,z.2.2.2))

def adjacentCode : Formula Bit adjacent := by fixed_formula [slotCode]

def question (z : Room.Workspace W V × Commit.Cell) : Contact.Shelf × Commit.Cell :=
  (((z.1.1.2.1.1.2.2.2,z.1.1.1),z.1.1.2.2),z.2)

theorem question_view : View Bit (@question W V) := by unfold question; certify_cost

def consult (W : Type) (p : Entry V) : Room.Contact W V where
  run z :=
    Cost.bind (adjacentCode.run (question z)) fun u =>
    let w := frame p.run (z.1.1,z.1.2,u)
    (((w.1.1,w.1.2.1),w.1.2.2),w.2)
  checked := .bind (.input question_view adjacentCode.check)
    (.input (.comp (.split .fst .arg) .assoc) (.output (.frame p.checked) .unassoc))

def mount (F : Thick.Device W E) (scope : Focus V (Desk F)) : Room.Contact W V :=
  consult W (scope.lift F.entry)

noncomputable def extra := adjacentCode.bounded.choose + 1

noncomputable def quote (F : Thick.Device W E) (n : ℕ) := F.cost n + extra

theorem consult_spec {p : Entry V} {v : V} {a : Room.Static W}
    {cell : Commit.Cell} {x y : Axis.Face} {u : Bit} {c : ℕ}
    (eq : adjacent (question ((a,v),cell)) = (x,y))
    (ok : Posts.Reads p v (x,y) u c) :
    Posts.Reads (consult W p) (a,v) cell u (c + extra) := by
  have z := adjacentCode.bounded.choose_spec (question ((a,v),cell))
  simp only [Posts.Reads,consult,Cost.bind,adjacentCode.value,eq,frame,ok.1]
  exact ⟨True.intro,by unfold extra; have := ok.2; omega⟩

end GMP.Console
