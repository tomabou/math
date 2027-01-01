import PfaffianRecognition.SearchCost

/-!
# Cost of isolating one binary equation

Each pass keeps an entry unchanged or replaces it by zero. The same
height bound works throughout the loop. Its output has height zero.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm
open scoped Classical

variable {F : Type} [Field F] [Height F] {n m X : ℕ}

def certClash (F : Type) [Field F] [Height F] (n m : ℕ) :
    Cert F (fun _ : Graph n m × Fin m × Fin m => True)
      (fun p => decide (Clash p.1 p.2.1 p.2.2)) 200 := by
  let z := Cert.id (F := F) (P := fun _ : Graph n m × Fin m × Fin m => True)
  let e := z.snd.fst
  let f := z.snd.snd
  let l := z.fst.read e
  let r := z.fst.read f
  let b := either (l.snd.eqI r.fst) (l.snd.eqI r.snd)
  let c := either (l.fst.eqI r.fst) (either (l.fst.eqI r.snd) b)
  exact (both (opposite (e.eqI f)) c).weaken (by simp only [Index.width_fin]; decide)

def forceCost (m : ℕ) := (m+1)*224

def certForce : Cert F (fun _ : Single n m F => True)
    (fun u => force u.1.1 u.1.2 u.2) (forceCost m) := by
  let z := Cert.id (F := F) (P := fun _ : Single n m F × Fin m => True)
  let p := z.fst.fst.fst.pair (z.fst.fst.snd.pair z.snd)
  let d := p.thenDo (certClash F n m) fun _ _ => trivial
  let a := chooseIf d Cert.zero (z.fst.snd.read z.snd)
  let t := Cert.tab (P := fun _ : Single n m F => True) (f := fun u => force u.1.1 u.1.2 u.2) a
  exact t.weaken (by rw [Fintype.card_fin]; exact le_rfl)

def conflictCost (m X : ℕ) :=
  let nz := 7+X+4
  pickCost (m*m) 3 (207+(nz+nz+2)+2)

def certConflict (X : ℕ) :
    Cert F (fun w : Graph n m × Point m F => VBound X w.2)
      (fun w => pick (conflicts w.1 w.2)) (conflictCost m X) := by
  let P (w : Graph n m × Point m F) := VBound X w.2
  let z := Cert.id (F := F) (P := fun v : (Graph n m × Point m F) × Fin m × Fin m => P v.1)
  let d := (z.fst.fst.pair z.snd).thenDo (certClash F n m) fun _ _ => trivial
  let a := opposite ((z.fst.snd.read z.snd.fst).isZero (s := X) fun _ h => h _)
  let b := opposite ((z.fst.snd.read z.snd.snd).isZero (s := X) fun _ h => h _)
  let t := certPick (P := P) (f := fun w => conflicts w.1 w.2) (both d (both a b))
  exact t.weaken (by rw [Fintype.card_prod,Fintype.card_fin]; exact le_rfl)

abbrev Conflict (n m : ℕ) (F : Type) := Job n m F × Fin m × Fin m

def cutCost (n m X : ℕ) :=
  let d := 7+eraseCost m+1
  let b := 3+d+1+testCost n m X+1
  b+d+(12+forceCost m+1)+1

def certCut (X : ℕ) :
    Cert F (fun w : Conflict n m F => VBound X w.1.2)
      (fun w => if test w.1.1.1 w.1.1.2 (erase w.2.1 w.1.2) then erase w.2.1 w.1.2
        else force w.1.1.1 w.2.1 w.1.2) (cutCost n m X) := by
  let w := Cert.id (F := F) (P := fun v : Conflict n m F => VBound X v.1.2)
  let d := (w.snd.fst.pair w.fst.snd).thenDo certErase fun _ _ => trivial
  let b := (w.fst.fst.pair d).thenDo (certTest X) fun _ h => erase_bound h _
  let e := ((w.fst.fst.fst.pair w.snd.fst).pair w.fst.snd).thenDo certForce fun _ _ => trivial
  exact branch b d e

def shrinkCost (n m X : ℕ) := (6+conflictCost m X+1)+2+cutCost n m X+1

def certShrink (X : ℕ) :
    Cert F (fun w : Job n m F => VBound X w.2) (fun w => shrink w.1.1 w.1.2 w.2)
      (shrinkCost n m X) := by
  let z := Cert.id (F := F) (P := fun w : Job n m F => VBound X w.2)
  let a := (z.fst.fst.pair z.snd).thenDo (certConflict X) fun _ h => h
  exact a.optCase (z.snd.restrict fun _ h => h.1) ((certCut X).restrict fun _ h => h.1)

lemma shrink_bound (G : Graph n m) (u : Bits m) {x : Point m F} (h : VBound X x) :
    VBound X (shrink G u x) := by
  unfold shrink
  cases pick (conflicts G x) with
  | none => exact h
  | some p =>
    rw [Option.elim_some]
    split
    · exact erase_bound h _
    · exact force_bound h _ _

lemma iter_bound (G : Graph n m) (u : Bits m) {x : Point m F} (h : VBound X x) (k : ℕ) :
    VBound X ((shrink G u)^[k] x) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact shrink_bound G u ih

lemma isolate_bound (G : Graph n m) (u : Bits m) (x : Point m F) :
    VBound 0 (isolate G u x) := by
  intro i
  unfold isolate normalize
  split <;> simp

def normCost (m X : ℕ) := (m+1)*(5+X+7)

def certNormalize (X : ℕ) :
    Cert F (fun x : Point m F => VBound X x) normalize (normCost m X) := by
  let z := Cert.id (F := F) (P := fun w : Point m F × Fin m => VBound X w.1)
  let t := (z.fst.read z.snd).isZero (s := X) fun _ h => h _
  let w := Cert.tab (P := fun x : Point m F => VBound X x) (f := normalize)
    (t.branch Cert.zero Cert.one)
  exact w.weaken (by rw [Fintype.card_fin]; exact le_rfl)

def isolateCost (n m X : ℕ) :=
  2+(m+1)*(6+shrinkCost n m X+1+2)+normCost m X+1

def certIsolate (X : ℕ) :
    Cert F (fun q : Job n m F => VBound X q.2)
      (fun q => isolate q.1.1 q.1.2 q.2) (isolateCost n m X) := by
  let P (q : Job n m F) := VBound X q.2
  let inv (_ : ℕ) (_ : Job n m F) (y : Point m F) := VBound X y
  let z := Cert.id (F := F) (P := P)
  let w := Cert.id (F := F) (P := fun p : Job n m F × Point m F =>
    P p.1 ∧ ∃ i < m, inv i p.1 p.2)
  let step := (w.fst.fst.pair w.snd).thenDo (certShrink X) (fun _ h => by
    obtain ⟨_,_,k⟩ := h.2
    exact k)
  let loop := Cert.loop (P := P) (step := fun q => shrink q.1.1 q.1.2)
    m inv z.snd (fun _ h => h) step (fun _ _ _ _ _ h => shrink_bound _ _ h)
  exact loop.thenDo (certNormalize X) (fun _ h => iter_bound _ _ h _)

end Pfaffian.Cost
