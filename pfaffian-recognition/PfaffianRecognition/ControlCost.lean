import PfaffianRecognition.Answer
import Model

/-!
# Certified Boolean tests and control flow

All graph accesses are reads of the input array. A Boolean decision
about a proposition must be compiled from comparisons or scalar tests.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank
open scoped Classical

variable {F X Y : Type} [Field F] [Height F] [Carrier F X] [Carrier F Y]
  {P : X → Prop} {a b c n m : ℕ}

def branch {f : X → Bool} {y z : X → Y} (h : Cert F P f a)
    (k : Cert F P y b) (l : Cert F P z c) :
    Cert F P (fun x => if f x then y x else z x) (a+b+c+1) :=
  h.branch (k.restrict fun _ t => t.1) (l.restrict fun _ t => t.1)

def chooseIf {p : X → Prop} [DecidablePred p] {y z : X → Y}
    (h : Cert F P (fun x => decide (p x)) a) (k : Cert F P y b) (l : Cert F P z c) :
    Cert F P (fun x => if p x then y x else z x) (a+b+c+1) :=
  (branch h k l).congr fun _ _ => by simp

def both {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (h : Cert F P (fun x => decide (p x)) a) (k : Cert F P (fun x => decide (q x)) b) :
    Cert F P (fun x => decide (p x ∧ q x)) (a+b+2) :=
  (chooseIf h k (Cert.bool false)).congr fun x _ => by by_cases t : p x <;> simp [t]

def either {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (h : Cert F P (fun x => decide (p x)) a) (k : Cert F P (fun x => decide (q x)) b) :
    Cert F P (fun x => decide (p x ∨ q x)) (a+1+b+1) :=
  (chooseIf h (Cert.bool true) k).congr fun x _ => by by_cases t : p x <;> simp [t]

def opposite {p : X → Prop} [DecidablePred p] (h : Cert F P (fun x => decide (p x)) a) :
    Cert F P (fun x => decide (¬p x)) (a+3) :=
  (chooseIf h (Cert.bool false) (Cert.bool true)).congr fun x _ => by
    by_cases t : p x <;> simp [t]

def bitXor {f g : X → Bool} (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => f x ^^ g x) (a+(b+3)+b+1) :=
  (branch h (branch k (Cert.bool false) (Cert.bool true)) k).congr fun x _ => by
    cases f x <;> cases g x <;> rfl

def less {f g : X → Fin n} (h : Cert F P f a) (k : Cert F P g b) :
    Cert F P (fun x => decide (f x < g x)) (a+1+(b+1)+1) :=
  (h.val.lt k.val).congr fun _ _ => by simp only [Fin.lt_def]

def pickCost (N w b : ℕ) := (N+1)*(b+5+w+2)

def certPick {ι : Type} [Index ι] [Fintype ι] {f : X → ι → Bool}
    (h : Cert F (fun q : X × ι => P q.1) (fun q => f q.1 q.2) b) :
    Cert F P (fun x => pick (f x)) (pickCost (Fintype.card ι) (Index.width ι) b) := by
  let z := Cert.id (F := F) (P := fun q : X × ι => P q.1)
  exact Cert.scan (P := P) (f := fun x i => if f x i then some i else none)
    (branch h z.snd.some Cert.none)

/-- Bound for one pair of input positions, independent of n and m. -/
def certMalformed (F : Type) [Field F] [Height F] (n m : ℕ) :
    Cert F (fun _ : Graph n m × Fin m × Fin m => True)
      (fun q => malformed q.1 q.2) 100 := by
  let x := Cert.id (F := F) (P := fun _ : Graph n m × Fin m × Fin m => True)
  let i := x.snd.fst
  let j := x.snd.snd
  let l := x.fst.read i
  let r := x.fst.read j
  let order := less l.fst l.snd
  let dup := both (l.eqI r) (opposite (i.eqI j))
  exact (either (opposite order) dup).weaken (by
    simp only [Index.width_prod,Index.width_fin]; decide)

def listCost (m : ℕ) := pickCost (m*m) 3 100 + 3

def certCheckList (F : Type) [Field F] [Height F] (n m : ℕ) :
    Cert F (fun _ : Graph n m => True) checkList (listCost m) := by
  let scan := certPick (P := fun _ : Graph n m => True) (f := malformed) (certMalformed F n m)
  exact (scan.optCase (Cert.bool true) (Cert.bool false)).weaken (by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact le_rfl)

end Pfaffian.Cost
