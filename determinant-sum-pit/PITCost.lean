import PITPrepare
import PITDetCost

/-!
# Evaluation and the two nested searches

The certificate for the complete search composes the same code for the
auxiliary field and for direct rational arithmetic. Every final trial
computes the original sum, including trials at singular points.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm
open scoped Classical

variable {s d m n g : ℕ} {F : Type} [Field F] [Height F]

def detHeight (m H : ℕ) := (m+1)^3 * (H+1)
def termHeight (m n H X : ℕ) := H + detHeight m (evalHeight n H X)

theorem ht_term {H X : ℕ} {p : Batch s m n F} {x : Point n F} (h : BatchBound H p)
    (hx : VBound X x) (j : Fin s) :
    ht ((p j).1 * vals p x j) ≤ termHeight m n H X := by
  apply (ht_mul _ _).trans
  apply Nat.add_le_add (h j).1
  simpa only [detHeight,Fintype.card_fin] using ht_det (eval_bound (h j).2 hx)

theorem ht_total {H X : ℕ} {p : Batch s m n F} {x : Point n F} (h : BatchBound H p)
    (hx : VBound X x) : ht (total p x) ≤ s*(termHeight m n H X+1) := by
  simpa only [Fintype.card_fin] using ht_sum (ht_term h hx)

def totalCost (s m n H X : ℕ) :=
  let E := evalHeight n H X
  let ev := 11+evalCost m m n H X+1
  let term := 7+(ev+Det.detCost m E+1)+H+detHeight m E+1
  (s+1)*(term+1+termHeight m n H X+3)

def testCost (s m n H G X : ℕ) :=
  let W := X+G+1
  let moved := 6+WS.pointAddCost n X G+1
  let sum := 4+moved+1+totalCost s m n H W+1
  sum+s*(termHeight m n H W+1)+1+1+1+1

def innerCost (t : Config s d) (m n g H G X : ℕ) :=
  WS.findCost (depth t) n g 3 (testCost s m n H G X)+1+1+1

def localCost (t : Config s d) (m n g H G X : ℕ) :=
  2+centerCost t m n g H G X+1+innerCost t m n g H G (destHeight t n G X)+1

def tryCost (t : Config s d) (m n g H G : ℕ) :=
  let mix := 6+mixCost s n (reach t.single n G m) G+1
  3+mix+1+localCost t m n g H G (mixHeight t m n G)+1

def outerCost (t : Config s d) (m n g H G : ℕ) :=
  WS.findCost (s+1) s g 3 (tryCost t m n g H G)+2+1+1

def searchCost (t : Config s d) (m n g H G : ℕ) :=
  1+startsCost t m n g H G+1+outerCost t m n g H G+1

def certTotal (H X : ℕ) :
    Cert F (fun q : Batch s m n F × Point n F => BatchBound H q.1 ∧ VBound X q.2)
      (fun q => total q.1 q.2) (totalCost s m n H X) := by
  let P (q : Batch s m n F × Point n F) := BatchBound H q.1 ∧ VBound X q.2
  let x := Cert.id (F := F) (P := fun u : (Batch s m n F × Point n F) × Fin s => P u.1)
  let j := x.fst.fst.read x.snd
  let ev := (j.snd.pair x.fst.snd).thenDo (certEval H X)
    (fun u h => ⟨(h.1 u.2).2,h.2⟩)
  let det := ev.thenDo (Det.certDet (evalHeight n H X))
    (fun u h => eval_bound (h.1 u.2).2 h.2)
  let term := j.fst.mul det (s := H) (t := detHeight m (evalHeight n H X))
    (fun u h => (h.1 u.2).1) (fun u h => by
      simpa only [detHeight,Fintype.card_fin] using ht_det (eval_bound (h.1 u.2).2 h.2))
  let f (q : Batch s m n F × Point n F) (i : Fin s) := (q.1 i).1 * vals q.1 q.2 i
  exact (Cert.sum (P := P) (f := f) term (fun _ h => ht_term h.1 h.2)).weaken
    (by rw [Fintype.card_fin]; exact le_rfl)

def certTest (H G X : ℕ) :
    Cert F (fun u : At s m n g F × Point n F => AtBound H G X u.1 ∧ VBound G u.2)
      (fun u => test u.1.1.1 u.1.2 u.2) (testCost s m n H G X) := by
  let P (u : At s m n g F × Point n F) := AtBound H G X u.1 ∧ VBound G u.2
  let x := Cert.id (F := F) (P := P)
  let moved := (x.fst.snd.pair x.snd).thenDo (WS.certPointAdd X G)
    (fun _ h => ⟨h.1.2,h.2⟩)
  let sum := (x.fst.fst.fst.pair moved).thenDo (certTotal H (X+G+1))
    (fun _ h => ⟨h.1.1.1,add_bound h.1.2 h.2⟩)
  let zero := sum.isZero (fun _ h => ht_total h.1.1.1 (add_bound h.1.2 h.2))
  exact zero.branch (Cert.bool false) (Cert.bool true)

def inner (t : Config s d) (q : At s m n g F) :=
  (WS.findSmall (depth t) q.1.2 (test q.1.1 q.2)).elim false (fun _ => true)

def certInner (t : Config s d) (H G X : ℕ) :
    Cert F (fun q : At s m n g F => AtBound H G X q)
      (inner t) (innerCost t m n g H G X) := by
  let x := Cert.id (F := F) (P := fun q : At s m n g F => AtBound H G X q)
  let scan := WS.certFindSmall (p := fun q : At s m n g F => test q.1.1 q.2) (H := G)
    (depth t) x.fst.snd (fun _ h => h.1.2) (certTest H G X)
  exact scan.optCase (Cert.bool false) (Cert.bool true)

def certLocal (t : Config s d) (H G X : ℕ) :
    Cert F (fun q : At s m n g F => AtBound H G X q)
      (fun q => localTest t q.1.1 q.1.2 q.2) (localCost t m n g H G X) := by
  let x := Cert.id (F := F) (P := fun q : At s m n g F => AtBound H G X q)
  exact (x.fst.pair (certCenter t H G X)).thenDo (certInner t H G (destHeight t n G X))
    (fun _ h => ⟨h.1,ht_center t h.1.2 h.2⟩)

abbrev Pool (s m n g : ℕ) (F : Type) := Query s m n g F × Samples s n F

def PoolBound (t : Config s d) (H G : ℕ) (w : Pool s m n g F) :=
  QueryBound H G w.1 ∧ ∀ j, VBound (reach t.single n G m) (w.2 j)

def certTry (t : Config s d) (H G : ℕ) :
    Cert F (fun u : Pool s m n g F × Point s F => PoolBound t H G u.1 ∧ VBound G u.2)
      (fun u => trialMix t u.1.1.1 u.1.1.2 u.1.2 u.2) (tryCost t m n g H G) := by
  let x := Cert.id (F := F) (P := fun u : Pool s m n g F × Point s F =>
    PoolBound t H G u.1 ∧ VBound G u.2)
  let mix := (x.fst.snd.pair x.snd).thenDo (certMix (reach t.single n G m) G)
    (fun _ h => ⟨h.1.2,h.2⟩)
  exact (x.fst.fst.pair mix).thenDo (certLocal t H G (mixHeight t m n G))
    (fun _ h => ⟨h.1.1,ht_mix h.1.2 h.2⟩)

def outer (t : Config s d) (w : Pool s m n g F) : ℕ :=
  (WS.findSmall (s+1) w.1.2 (trialMix t w.1.1 w.1.2 w.2)).elim 1 (fun _ => 0)

def certOuter (t : Config s d) (H G : ℕ) :
    Cert F (fun w : Pool s m n g F => PoolBound t H G w)
      (outer t) (outerCost t m n g H G) := by
  let x := Cert.id (F := F) (P := fun w : Pool s m n g F => PoolBound t H G w)
  let scan := WS.certFindSmall (p := fun w : Pool s m n g F => trialMix t w.1.1 w.1.2 w.2)
    (H := G) (s+1) x.fst.snd (fun _ h => h.1.2) (certTry t H G)
  exact scan.optCase (Cert.num 1) (Cert.num 0)

def certSearch (t : Config s d) (H G : ℕ) :
    Cert F (fun q : Query s m n g F => QueryBound H G q)
      (fun q => answer t q.1 q.2) (searchCost t m n g H G) := by
  let x := Cert.id (F := F) (P := fun q : Query s m n g F => QueryBound H G q)
  exact (x.pair (certStarts t H G)).thenDo (certOuter t H G)
    (fun _ h => ⟨h,startsBound t h.2⟩)

end BoundedRank.PIT
