import PfaffianRecognition.EliminationCost

/-!
# A certified orientation algorithm over the auxiliary field
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm

variable {F : Type} [Field F] [Height F] {n m g : ℕ}

def orientCost (m : ℕ) := (m+1)*10

def certOrient (F : Type) [Field F] [Height F] (m : ℕ) :
    Cert F (fun _ : Bits m => True) orient (orientCost m) := by
  let x := Cert.id (F := F) (P := fun _ : Bits m × Fin m => True)
  let a := Cert.tab (P := fun _ : Bits m => True) (f := orient) (x.fst.read x.snd.some.some)
  exact a.weaken (by rw [Fintype.card_fin]; exact le_rfl)

def selectCost (m : ℕ) := pickCost (m+2) 3 7 + 1 + (5+orientCost m+1+1) + 1

def certSelect (F : Type) [Field F] [Height F] (m : ℕ) :
    Cert F (fun _ : Family m => True) select (selectCost m) := by
  let x := Cert.id (F := F) (P := fun _ : Family m × Ix m => True)
  let col := x.fst.read x.snd
  let a := certPick (P := fun _ : Family m => True) (f := fun C i => C i none)
    (col.read Cert.none)
  let b := (col.thenDo (certOrient F m) fun _ _ => trivial).some
  exact (a.optCase Cert.none (b.restrict fun _ _ => trivial)).weaken
    (by simp only [Ix,Fintype.card_option,Fintype.card_fin]; exact le_rfl)

def systemCost (t : Plan) (n m g H : ℕ) :=
  1+centerCost t n m g H+1+reduceCost t.last n m g H (centerHeight t n m H)+1

def solveCost (t : Plan) (n m g H : ℕ) := systemCost t n m g H + selectCost m + 1
def answerCost (t : Plan) (n m g H : ℕ) := 2+listCost m+1+solveCost t n m g H+2

def certSystem (t : Plan) (H : ℕ) : Cert F (fun q : Query n m g F => VBound H q.2)
    (fun q => system t q.1 q.2) (systemCost t n m g H) := by
  let z := Cert.id (F := F) (P := fun q : Query n m g F => VBound H q.2)
  exact (z.pair (certCenter t H)).thenDo
    (certReduce t.last H (centerHeight t n m H)) fun _ h => ⟨h,center_bound t _ h⟩

def certSolve (t : Plan) (H : ℕ) : Cert F (fun q : Query n m g F => VBound H q.2)
    (fun q => solve t q.1 q.2) (solveCost t n m g H) :=
  (certSystem t H).thenDo (certSelect F m) fun _ _ => trivial

def certAnswer (t : Plan) (H : ℕ) : Cert F (fun q : Query n m g F => VBound H q.2)
    (fun q => answer t q.1 q.2) (answerCost t n m g H) := by
  let z := Cert.id (F := F) (P := fun q : Query n m g F => VBound H q.2)
  let a := z.fst.thenDo (certCheckList F n m) fun _ _ => trivial
  exact branch a (certSolve t H) Cert.none

end Pfaffian.Cost
