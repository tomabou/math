import PfaffianRecognition.ExtractCost

/-!
# The binary projection loop and its output

The fixed-length outer loop stores only Boolean columns. One numerical
grid witness leads to one normalized point of height zero, shared by all
columns in that update.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm

variable {F : Type} [Field F] [Height F] {n m g L H X : ℕ}

abbrev Correction (n m : ℕ) (F : Type) := Job n m F × Family m
abbrev Current (n m g : ℕ) (F : Type) := Frame n m g F × Family m
abbrev Update (n m g : ℕ) (F : Type) := Current n m g F × Ix m × Point m F

def columnsCost (m b : ℕ) := (m+2+1)*(b+3+2)

def startCost (m : ℕ) := columnsCost m (columnsCost m 9)

def certStart {Y : Type} [Carrier F Y] (P : Y → Prop) (m : ℕ) :
    Cert F P (fun _ => start m) (startCost m) := by
  let z := Cert.id (F := F) (P := fun w : (Y × Ix m) × Ix m => P w.1.1)
  let a := Cert.tab (P := fun w : Y × Ix m => P w.1) (f := fun w => start m w.2)
    (z.fst.snd.eqI z.snd)
  let b := Cert.tab (P := P) (f := fun _ => start m) a
  exact b.weaken (by simp only [Ix,Fintype.card_option,Fintype.card_fin]; exact le_rfl)

def correctCost (m : ℕ) := 2+columnsCost m 25+3+1

def certCorrect (F : Type) [Field F] [Height F] (m : ℕ) :
    Cert F (fun _ : Bool × Bits m × Bits m => True)
      (fun u => correct u.1 u.2.1 u.2.2) (correctCost m) := by
  let P (_ : Bool × Bits m × Bits m) := True
  let z := Cert.id (F := F) (P := fun _ : (Bool × Bits m × Bits m) × Ix m => True)
  let bits := bitXor (z.fst.snd.snd.read z.snd) (z.fst.snd.fst.read z.snd)
  let a := Cert.tab (P := P) (f := fun u i => u.2.2 i ^^ u.2.1 i) bits
  let w := Cert.id (F := F) (P := P)
  exact (branch w.fst a w.snd.snd).weaken
    (by simp only [Ix,Fintype.card_option,Fintype.card_fin]; exact le_rfl)

def eliminateCost (n m : ℕ) :=
  let test := 17+testCost n m 0+1
  columnsCost m (test+12+1+correctCost m+1)

def certEliminate : Cert F (fun q : Correction n m F => VBound 0 q.1.2)
    (fun q => eliminate q.1.1.1 q.1.2 q.1.1.2 q.2) (eliminateCost n m) := by
  let P (q : Correction n m F) := VBound 0 q.1.2
  let z := Cert.id (F := F) (P := fun v : Correction n m F × Ix m => P v.1)
  let q := z.fst.fst
  let w := z.fst.snd.read z.snd
  let test := ((q.fst.fst.pair w).pair q.snd).thenDo (certTest 0) fun _ h => h
  let t := (test.pair (q.fst.snd.pair w)).thenDo (certCorrect F m) fun _ _ => trivial
  let a := Cert.tab (P := P) (f := fun u => eliminate u.1.1.1 u.1.2 u.1.1.2 u.2) t
  exact a.weaken (by simp only [Ix,Fintype.card_option,Fintype.card_fin]; exact le_rfl)

def violationCost (L n m g H X : ℕ) :=
  columnsCost m (10+searchCost L n m g H X+1+1+7+1)

def certViolation (L H X : ℕ) :
    Cert F (fun q : Current n m g F => Bounded H X q.1)
      (fun q => violation L q.1.1.2 q.1.1.1 q.1.2 q.2) (violationCost L n m g H X) := by
  let P (q : Current n m g F) := Bounded H X q.1
  let z := Cert.id (F := F) (P := fun w : Current n m g F × Ix m => P w.1)
  let v := z.fst.snd.read z.snd
  let a := (z.fst.fst.pair v).thenDo (certSearch L H X) fun _ h => h
  let w := Cert.id (F := F) (P := fun _ : (Current n m g F × Ix m) × Point m F => True)
  let b := (w.fst.snd.pair w.snd).some
  let tag := a.optCase Cert.none (b.restrict fun _ _ => trivial)
  let f (q : Current n m g F) (i : Ix m) :=
    (search L q.1.1.2 q.1.1.1 q.1.2 (q.2 i)).elim none fun y => some (i,y)
  exact (Cert.scan (P := P) (f := f) tag).weaken
    (by simp only [Ix,Fintype.card_option,Fintype.card_fin]; exact le_rfl)

theorem violation_bound {grid : Fin g → F} {G : Graph n m} {x : Point m F} {C : Family m}
    {p : Ix m × Point m F} (b : violation L grid G x C = some p) (h : VBound H grid) :
    VBound H p.2 := by
  unfold violation Index.scan at b
  obtain ⟨j,_,t⟩ := List.exists_of_findSome?_eq_some b
  cases q : search L grid G x (C j) with
  | none => rw [q] at t; contradiction
  | some w =>
    rw [q,Option.elim_some] at t
    cases t
    exact WS.small_height h (search_some q).1

def updateCost (n m H X : ℕ) :=
  let move := 8+WS.pointAddCost m X H+1
  let r := 13+move+1+isolateCost n m (X+H+1)+1
  13+r+1+3+1+eliminateCost n m+1

def updateColumns (q : Update n m g F) : Family m :=
  let u := q.1.2 q.2.1
  let G := q.1.1.1.1
  eliminate G (isolate G u (q.1.1.2+q.2.2)) u q.1.2

def certUpdate (H X : ℕ) :
    Cert F (fun q : Update n m g F => Bounded H X q.1.1 ∧ VBound H q.2.2)
      updateColumns (updateCost n m H X) := by
  let z := Cert.id (F := F) (P := fun q : Update n m g F =>
    Bounded H X q.1.1 ∧ VBound H q.2.2)
  let a := z.fst.fst.fst.fst.pair (z.fst.snd.read z.snd.fst)
  let b := (z.fst.fst.snd.pair z.snd.snd).thenDo (WS.certPointAdd X H)
    (fun _ h => ⟨h.1.2,h.2⟩)
  let r := (a.pair b).thenDo (certIsolate (X+H+1)) (fun _ h => add_bound h.1.2 h.2)
  exact ((a.pair r).pair z.fst.snd).thenDo certEliminate fun _ _ => isolate_bound _ _ _

def passCost (L n m g H X : ℕ) := violationCost L n m g H X+2+updateCost n m H X+1

def certPass (L H X : ℕ) :
    Cert F (fun q : Current n m g F => Bounded H X q.1)
      (fun q => pass L q.1.1.2 q.1.1.1 q.1.2 q.2) (passCost L n m g H X) := by
  let z := Cert.id (F := F) (P := fun q : Current n m g F => Bounded H X q.1)
  let a := certViolation (F := F) (n := n) (m := m) (g := g) L H X
  exact a.optCase (z.snd.restrict fun _ h => h.1)
    ((certUpdate H X).restrict fun _ h => ⟨h.1,violation_bound h.2 h.1.1⟩)

def reduceCost (L n m g H X : ℕ) :=
  startCost m + (m+2+1)*(passCost L n m g H X+2)

def certReduce (L H X : ℕ) :
    Cert F (fun q : Frame n m g F => Bounded H X q)
      (fun q => reduce L q.1.2 q.1.1 q.2) (reduceCost L n m g H X) := by
  let P (q : Frame n m g F) := Bounded H X q
  let inv (_ : ℕ) (_ : Frame n m g F) (_ : Family m) := True
  exact Cert.loop (P := P) (step := fun q => pass L q.1.2 q.1.1 q.2)
    (m+2) inv (certStart P m) (fun _ _ => trivial)
    ((certPass L H X).restrict fun _ h => h.1) (fun _ _ _ _ _ _ => trivial)

end Pfaffian.Cost
