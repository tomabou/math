import PfaffianRecognition.DataCost

/-!
# Cost of a binary query

Two applications of the same difference operation mark an ordered pair.
Every determinant, sum, condition and scalar zero test is compiled.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Cost
open BoundedRank BoundedRank.Algorithm
open scoped Classical

variable {F : Type} [Field F] [Height F] {n m X : ℕ} {x : Point m F}

abbrev Job (n m : ℕ) (F : Type) := (Graph n m × Bits m) × Point m F
abbrev Single (n m : ℕ) (F : Type) := (Graph n m × Fin m) × Point m F
abbrev Double (n m : ℕ) (F : Type) := Single n m F × Fin m

def addHeight (a b : ℕ) := a+b+1

lemma plus_bound {x y : F} {a b : ℕ} (h : ht x ≤ a) (k : ht y ≤ b) :
    ht (x+y) ≤ addHeight a b := (ht_add _ _).trans (Nat.succ_le_succ (Nat.add_le_add h k))

lemma guard_bound {z : F} {a : ℕ} (p : Prop) [Decidable p] (h : ht z ≤ a) :
    ht (if p then z else 0) ≤ a := by split; exact h; simp

lemma sum_bound {a : ℕ} {v : Fin m → F} (h : VBound a v) :
    ht (∑ i, v i) ≤ m*(a+1) := by simpa only [Fintype.card_fin] using ht_sum h

def plusCost (a b s t : ℕ) := a+b+s+t+1

def sumCost (m b h : ℕ) := (m+1)*(b+1+h+3)

def diffCost (m c h : ℕ) :=
  let d := 6+eraseCost m+1
  plusCost (2+c+1) (3+d+1+c+1) h h

def certDiff {Y : Type} [Carrier F Y] {c h : ℕ} {f : Y × Point m F → F}
    (a : Cert F (fun u : Y × Point m F => VBound X u.2) f c)
    (size : ∀ u, VBound X u.2 → ht (f u) ≤ h) :
    Cert F (fun q : (Y × Point m F) × Fin m => VBound X q.1.2)
      (fun q => f q.1 + f (q.1.1,erase q.2 q.1.2)) (diffCost m c h) := by
  let z := Cert.id (F := F) (P := fun q : (Y × Point m F) × Fin m => VBound X q.1.2)
  let d := (z.snd.pair z.fst.snd).thenDo certErase fun _ _ => trivial
  let b := z.fst.thenDo a fun _ h => h
  let e := (z.fst.fst.pair d).thenDo a fun _ h => erase_bound h _
  exact b.add e (fun _ h => size _ h) (fun _ h => size _ (erase_bound h _))

def markHeight (n m X : ℕ) := addHeight (detHeight n m X) (detHeight n m X)
def bothHeight (n m X : ℕ) := addHeight (markHeight n m X) (markHeight n m X)
def markCost (n m X : ℕ) := 10 + diffCost m (detCost n m X) (detHeight n m X) + 1
def bothCost (n m X : ℕ) := diffCost m (markCost n m X) (markHeight n m X)

theorem mark_bound (G : Graph n m) (e : Fin m) (h : VBound X x) :
    ht (mark G e x) ≤ markHeight n m X :=
  plus_bound (det_bound G h) (det_bound G (erase_bound h e))

theorem both_bound (G : Graph n m) (e f : Fin m) (h : VBound X x) :
    ht (markBoth G e f x) ≤ bothHeight n m X :=
  plus_bound (mark_bound G e h) (mark_bound G e (erase_bound h f))

def certMark (X : ℕ) :
    Cert F (fun q : Single n m F => VBound X q.2)
      (fun q => mark q.1.1 q.1.2 q.2) (markCost n m X) := by
  let z := Cert.id (F := F) (P := fun q : Single n m F => VBound X q.2)
  let d := certDiff (certDet (F := F) (n := n) (m := m) X) (fun u h => det_bound u.1 h)
  exact ((z.fst.fst.pair z.snd).pair z.fst.snd).thenDo d fun _ h => h

def certBoth (X : ℕ) :
    Cert F (fun q : Double n m F => VBound X q.1.2)
      (fun q => markBoth q.1.1.1 q.1.1.2 q.2 q.1.2) (bothCost n m X) :=
  certDiff (certMark X) (fun u h => mark_bound u.1.1 u.1.2 h)

def crossValue (q : Job n m F) (e f : Fin m) :=
  if Cross q.1.1 e f then markBoth q.1.1 e f q.2 else 0

def edgeValue (q : Job n m F) (e : Fin m) :=
  if orient q.1.2 e then mark q.1.1 e q.2 else 0

def edgeSum (q : Job n m F) := ∑ e, edgeValue q e
def crossSum (q : Job n m F) := ∑ e, ∑ f, crossValue q e f
def signValue (q : Job n m F) := if q.1.2 (some none) then (tutte q.1.1 q.2).det else 0

def edgeHeight (n m X : ℕ) := m*(markHeight n m X+1)
def crossHeight (n m X : ℕ) := m*(m*(bothHeight n m X+1)+1)
def rightHeight (n m X : ℕ) := addHeight (detHeight n m X) (edgeHeight n m X)
def badHeight (n m X : ℕ) := addHeight (crossHeight n m X) (rightHeight n m X)

theorem edge_bound (q : Job n m F) (h : VBound X q.2) (e : Fin m) :
    ht (edgeValue q e) ≤ markHeight n m X := guard_bound _ (mark_bound _ _ h)

theorem cross_bound (q : Job n m F) (h : VBound X q.2) (e f : Fin m) :
    ht (crossValue q e f) ≤ bothHeight n m X := guard_bound _ (both_bound _ _ _ h)

theorem sign_bound (q : Job n m F) (h : VBound X q.2) :
    ht (signValue q) ≤ detHeight n m X := guard_bound _ (det_bound _ h)

theorem left_bound (q : Job n m F) (h : VBound X q.2) :
    ht (if q.1.2 none then crossSum q else 0) ≤ crossHeight n m X :=
  guard_bound _ (sum_bound fun e => sum_bound (cross_bound q h e))

theorem right_bound (q : Job n m F) (h : VBound X q.2) :
    ht (signValue q + edgeSum q) ≤ rightHeight n m X :=
  plus_bound (sign_bound q h) (sum_bound (edge_bound q h))

theorem bad_bound (q : Job n m F) (h : VBound X q.2) :
    ht (bad q.1.1 q.1.2 q.2) ≤ badHeight n m X :=
  plus_bound (left_bound q h) (right_bound q h)

def edgeSumCost (n m X : ℕ) :=
  sumCost m (9+(11+markCost n m X+1)+2) (markHeight n m X)

def crossSumCost (n m X : ℕ) :=
  let a := sumCost m (100+(17+bothCost n m X+1)+2) (bothHeight n m X)
  sumCost m a (m*(bothHeight n m X+1))

def signCost (n m X : ℕ) := 6+(6+detCost n m X+1)+2
def leftCost (n m X : ℕ) := 5+crossSumCost n m X+2
def rightCost (n m X : ℕ) :=
  plusCost (signCost n m X) (edgeSumCost n m X) (detHeight n m X) (edgeHeight n m X)
def badCost (n m X : ℕ) :=
  plusCost (leftCost n m X) (rightCost n m X) (crossHeight n m X) (rightHeight n m X)
def testCost (n m X : ℕ) := badCost n m X + badHeight n m X + 4

def certEdges (X : ℕ) : Cert F (fun q : Job n m F => VBound X q.2)
    edgeSum (edgeSumCost n m X) := by
  let P (q : Job n m F) := VBound X q.2
  let z := Cert.id (F := F) (P := fun u : Job n m F × Fin m => P u.1)
  let a := z.fst.fst.snd.read z.snd.some.some
  let d := ((z.fst.fst.fst.pair z.snd).pair z.fst.snd).thenDo (certMark X) (fun _ h => h)
  let v := branch a d Cert.zero
  exact (Cert.sum (P := P) (f := edgeValue) v (fun _ h => edge_bound _ h)).weaken
    (by rw [Fintype.card_fin]; exact le_rfl)

def certCrosses (X : ℕ) : Cert F (fun q : Job n m F => VBound X q.2)
    crossSum (crossSumCost n m X) := by
  let P (q : Job n m F) := VBound X q.2
  let Q (u : Job n m F × Fin m) := P u.1
  let z := Cert.id (F := F) (P := fun v : (Job n m F × Fin m) × Fin m => Q v.1)
  let G := z.fst.fst.fst.fst
  let l := G.read z.fst.snd
  let r := G.read z.snd
  let t := both (less l.fst r.fst) (both (less r.fst l.snd) (less l.snd r.snd))
  let args := ((G.pair z.fst.snd).pair z.fst.fst.snd).pair z.snd
  let d := args.thenDo (certBoth X) fun _ h => h
  let a := chooseIf (t.weaken (b := 100) (by decide)) d Cert.zero
  let y := Cert.sum (P := Q) (f := fun u => crossValue u.1 u.2) a
    (fun _ h => cross_bound _ h _)
  let tot := Cert.sum (P := P) (f := fun q e => ∑ f, crossValue q e f) y
    (fun q h e => sum_bound (cross_bound q h e))
  exact tot.weaken (by rw [Fintype.card_fin]; exact le_rfl)

def certSign (X : ℕ) : Cert F (fun q : Job n m F => VBound X q.2)
    signValue (signCost n m X) := by
  let z := Cert.id (F := F) (P := fun q : Job n m F => VBound X q.2)
  let a := z.fst.snd.read (Cert.none.some)
  let d := (z.fst.fst.pair z.snd).thenDo (certDet X) (fun _ h => h)
  exact branch a d Cert.zero

def certBad (X : ℕ) : Cert F (fun q : Job n m F => VBound X q.2)
    (fun q => bad q.1.1 q.1.2 q.2) (badCost n m X) := by
  let z := Cert.id (F := F) (P := fun q : Job n m F => VBound X q.2)
  let l := branch (z.fst.snd.read Cert.none) (certCrosses X) Cert.zero
  let r := (certSign (n := n) (m := m) (F := F) X).add (certEdges X)
    (fun q h => sign_bound q h)
    (fun q h => sum_bound (edge_bound q h))
  exact l.add r (fun q h => left_bound q h) (fun q h => right_bound q h)

def certTest (X : ℕ) : Cert F (fun q : Job n m F => VBound X q.2)
    (fun q => test q.1.1 q.1.2 q.2) (testCost n m X) :=
  ((certBad X).isZero (fun q h => bad_bound q h)).branch (Cert.bool false) (Cert.bool true)

end Pfaffian.Cost
