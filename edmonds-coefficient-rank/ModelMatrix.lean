import Model
import ModelPoly
import Mathlib.Data.Matrix.Mul

/-!
# Matrix operations in the arithmetic and comparison model

Each procedure materializes its arguments once, then fills an output array.
A product uses a scalar loop for every output entry. The cost expressions
retain index widths, the costs of computing the arguments, and the scalar
height bounds needed by those loops.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

section Height
variable {F m n k : Type} [Field F] [Height F] {s t : ℕ}

theorem ht_zeroM (i : m) (j : n) : ht ((0 : Matrix m n F) i j) ≤ 0 := by simp

theorem ht_oneM [DecidableEq m] (i j : m) : ht ((1 : Matrix m m F) i j) ≤ 0 := by
  rw [Matrix.one_apply]
  split <;> simp

theorem ht_negM {A : Matrix m n F} (hA : ∀ i j, ht (A i j) ≤ s) (i : m) (j : n) :
    ht ((-A) i j) ≤ s := by
  rw [Matrix.neg_apply, ht_neg]
  exact hA i j

theorem ht_addM {A B : Matrix m n F}
    (hA : ∀ i j, ht (A i j) ≤ s) (hB : ∀ i j, ht (B i j) ≤ t) (i : m) (j : n) :
    ht ((A + B) i j) ≤ s + t + 1 :=
  (ht_add _ _).trans (Nat.succ_le_succ (Nat.add_le_add (hA _ _) (hB _ _)))

theorem ht_subM {A B : Matrix m n F}
    (hA : ∀ i j, ht (A i j) ≤ s) (hB : ∀ i j, ht (B i j) ≤ t) (i : m) (j : n) :
    ht ((A - B) i j) ≤ s + t + 1 :=
  (ht_sub _ _).trans (Nat.succ_le_succ (Nat.add_le_add (hA _ _) (hB _ _)))

theorem ht_mulM [Fintype n] {A : Matrix m n F} {B : Matrix n k F}
    (hA : ∀ i j, ht (A i j) ≤ s) (hB : ∀ i j, ht (B i j) ≤ t) (i : m) (j : k) :
    ht ((A * B) i j) ≤ Fintype.card n * (s + t + 1) := by
  rw [Matrix.mul_apply]
  exact ht_sum fun r => (ht_mul _ _).trans (Nat.add_le_add (hA i r) (hB r j))

end Height

section Costs

/-- A two-dimensional array fill with per-entry bound `c`. -/
def matrixTabCost (m n wm wn c : ℕ) := (m*n+1) * (c + (wm+wn+1) + 2)

def zeroCost (m n wm wn : ℕ) := matrixTabCost m n wm wn 1

def eyeCost (m wm : ℕ) := matrixTabCost m m wm wm (3+3+wm+1+1+1+1)

def negCost (m n wm wn a s : ℕ) := a + matrixTabCost m n wm wn (9+s+1) + 1

def subCost (m n wm wn a b s t : ℕ) :=
  a+b+1 + matrixTabCost m n wm wn (10+10+s+t+1) + 1

def mmCost (m n k wm wn wk a b s t : ℕ) :=
  let entry := (n+1) * (11+11+s+t+1 + wn + (s+t) + 3)
  a+b+1 + matrixTabCost m k wm wk entry + 1

end Costs

section Polynomial
variable {X : Type} {size m n k wm wn wk a b s t : X → ℕ}

theorem pbound_invHeight (hn : PBound size n) (hs : PBound size s) :
    PBound size (fun x => invHeight (n x) (s x)) :=
  (PBound.const 2).mul (((hn.add (.const 1)).pow 3).mul (hs.add (.const 1)))

theorem pbound_matrixTabCost (hm : PBound size m) (hn : PBound size n)
    (hwm : PBound size wm) (hwn : PBound size wn) (ha : PBound size a) :
    PBound size (fun x => matrixTabCost (m x) (n x) (wm x) (wn x) (a x)) :=
  ((hm.mul hn).add (.const 1)).mul ((ha.add ((hwm.add hwn).add (.const 1))).add (.const 2))

theorem pbound_zeroCost (hm : PBound size m) (hn : PBound size n)
    (hwm : PBound size wm) (hwn : PBound size wn) :
    PBound size (fun x => zeroCost (m x) (n x) (wm x) (wn x)) :=
  pbound_matrixTabCost hm hn hwm hwn (.const 1)

theorem pbound_eyeCost (hm : PBound size m) (hwm : PBound size wm) :
    PBound size (fun x => eyeCost (m x) (wm x)) :=
  pbound_matrixTabCost hm hm hwm hwm (((PBound.const 6).add hwm).add (.const 4))

theorem pbound_negCost (hm : PBound size m) (hn : PBound size n)
    (hwm : PBound size wm) (hwn : PBound size wn) (ha : PBound size a) (hs : PBound size s) :
    PBound size (fun x => negCost (m x) (n x) (wm x) (wn x) (a x) (s x)) :=
  (ha.add (pbound_matrixTabCost hm hn hwm hwn (((PBound.const 9).add hs).add (.const 1)))).add
    (.const 1)

theorem pbound_subCost (hm : PBound size m) (hn : PBound size n)
    (hwm : PBound size wm) (hwn : PBound size wn) (ha : PBound size a) (hb : PBound size b)
    (hs : PBound size s) (ht : PBound size t) :
    PBound size (fun x => subCost (m x) (n x) (wm x) (wn x) (a x) (b x) (s x) (t x)) :=
  (((ha.add hb).add (.const 1)).add (pbound_matrixTabCost hm hn hwm hwn
    ((((PBound.const 20).add hs).add ht).add (.const 1)))).add (.const 1)

theorem pbound_mmCost (hm : PBound size m) (hn : PBound size n) (hk : PBound size k)
    (hwm : PBound size wm) (hwn : PBound size wn) (hwk : PBound size wk)
    (ha : PBound size a) (hb : PBound size b) (hs : PBound size s) (ht : PBound size t) :
    PBound size (fun x => mmCost (m x) (n x) (k x) (wm x) (wn x) (wk x) (a x) (b x)
      (s x) (t x)) := by
  have term := (((PBound.const 22).add hs).add ht).add (.const 1)
  have entry := (hn.add (.const 1)).mul (((term.add hwn).add (hs.add ht)).add (.const 3))
  exact (((ha.add hb).add (.const 1)).add (pbound_matrixTabCost hm hk hwm hwk entry)).add (.const 1)

end Polynomial

namespace Cert

variable {X F m n k : Type} [Field F] [Height F] [Carrier F X] {P : X → Prop}
  [Fintype m] [Fintype n] [Fintype k] [Index m] [Index n] [Index k] {a b s t : ℕ}

/-- Filling a dense zero array still costs a loop. -/
def zeroM (m n : Type) [Fintype m] [Fintype n] [Index m] [Index n] :
    Cert F P (fun _ => (0 : Matrix m n F))
      (zeroCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n)) :=
  Cert.mat (f := fun _ => (0 : Matrix m n F)) Cert.zero

def oneM (m : Type) [Fintype m] [Index m] [DecidableEq m] :
    Cert F P (fun _ => (1 : Matrix m m F)) (eyeCost (Fintype.card m) (Index.width m)) := by
  let x := Cert.id (F := F) (P := fun p : X × (m × m) => P p.1)
  let h := (x.snd.fst.eqI x.snd.snd).branch Cert.one Cert.zero
  exact Cert.mat (P := P) (f := fun _ => (1 : Matrix m m F))
    (h.congr (fun _ _ => by simp [Matrix.one_apply]))

private def negBody :
    Cert F (fun x : Matrix m n F => ∀ i j, ht (x i j) ≤ s) (fun x => -x)
      (matrixTabCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n)
        (9+s+1)) := by
  let q (x : Matrix m n F) := ∀ i j, ht (x i j) ≤ s
  let x := Cert.id (F := F) (P := fun p : Matrix m n F × (m × n) => q p.1)
  let y := x.fst.getM x.snd.fst x.snd.snd
  exact Cert.mat (P := q) (f := fun x => -x) (y.neg fun p h => h p.2.1 p.2.2)

def negM {f : X → Matrix m n F} (hf : Cert F P f a)
    (h : ∀ x, P x → ∀ i j, ht (f x i j) ≤ s) :
    Cert F P (fun x => -(f x))
      (negCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n) a s) :=
  hf.thenDo negBody h

private def sameSize (s t : ℕ) (x : Matrix m n F × Matrix m n F) :=
  (∀ i j, ht (x.1 i j) ≤ s) ∧ ∀ i j, ht (x.2 i j) ≤ t

private def addBody :
    Cert F (fun x : Matrix m n F × Matrix m n F => sameSize s t x) (fun x => x.1 + x.2)
      (matrixTabCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n)
        (10+10+s+t+1)) := by
  let q := fun x : Matrix m n F × Matrix m n F => sameSize s t x
  let x := Cert.id (F := F) (P := fun p : (Matrix m n F × Matrix m n F) × (m × n) => q p.1)
  let l := x.fst.fst.getM x.snd.fst x.snd.snd
  let r := x.fst.snd.getM x.snd.fst x.snd.snd
  exact Cert.mat (P := q) (f := fun x => x.1 + x.2)
    (l.add r (fun _ h => h.1 _ _) (fun _ h => h.2 _ _))

private def subBody :
    Cert F (fun x : Matrix m n F × Matrix m n F => sameSize s t x) (fun x => x.1 - x.2)
      (matrixTabCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n)
        (10+10+s+t+1)) := by
  let q := fun x : Matrix m n F × Matrix m n F => sameSize s t x
  let x := Cert.id (F := F) (P := fun p : (Matrix m n F × Matrix m n F) × (m × n) => q p.1)
  let l := x.fst.fst.getM x.snd.fst x.snd.snd
  let r := x.fst.snd.getM x.snd.fst x.snd.snd
  exact Cert.mat (P := q) (f := fun x => x.1 - x.2)
    (l.sub r (fun _ h => h.1 _ _) (fun _ h => h.2 _ _))

def addM {f g : X → Matrix m n F} (hf : Cert F P f a) (hg : Cert F P g b)
    (h : ∀ x, P x → ∀ i j, ht (f x i j) ≤ s)
    (h' : ∀ x, P x → ∀ i j, ht (g x i j) ≤ t) :
    Cert F P (fun x => f x + g x)
      (subCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n) a b s t) :=
  (hf.pair hg).thenDo (addBody (s := s) (t := t)) (fun x hx => ⟨h x hx,h' x hx⟩)

def subM {f g : X → Matrix m n F} (hf : Cert F P f a) (hg : Cert F P g b)
    (h : ∀ x, P x → ∀ i j, ht (f x i j) ≤ s)
    (h' : ∀ x, P x → ∀ i j, ht (g x i j) ≤ t) :
    Cert F P (fun x => f x - g x)
      (subCost (Fintype.card m) (Fintype.card n) (Index.width m) (Index.width n) a b s t) :=
  (hf.pair hg).thenDo (subBody (s := s) (t := t)) (fun x hx => ⟨h x hx,h' x hx⟩)

private def productInputs (s t : ℕ) (x : Matrix m n F × Matrix n k F) :=
  (∀ i j, ht (x.1 i j) ≤ s) ∧ ∀ i j, ht (x.2 i j) ≤ t

private def mulBody :
    Cert F (fun x : Matrix m n F × Matrix n k F => productInputs s t x) (fun x => x.1 * x.2)
      (matrixTabCost (Fintype.card m) (Fintype.card k) (Index.width m) (Index.width k)
        ((Fintype.card n + 1) * (11+11+s+t+1 + Index.width n + (s+t) + 3))) := by
  let q := fun x : Matrix m n F × Matrix n k F => productInputs s t x
  let r := fun p : (Matrix m n F × Matrix n k F) × (m × k) => q p.1
  let term (p : (Matrix m n F × Matrix n k F) × (m × k)) (j : n) :=
    p.1.1 p.2.1 j * p.1.2 j p.2.2
  let x := Cert.id (F := F)
    (P := fun p : ((Matrix m n F × Matrix n k F) × (m × k)) × n => r p.1)
  let l := x.fst.fst.fst.getM x.fst.snd.fst x.snd
  let u := x.fst.fst.snd.getM x.snd x.fst.snd.snd
  let prod := l.mul u (fun _ h => h.1 _ _) (fun _ h => h.2 _ _)
  let total := Cert.sum (P := r) (f := term) prod (fun p h j =>
    (ht_mul _ _).trans (Nat.add_le_add (h.1 p.2.1 j) (h.2 j p.2.2)))
  exact Cert.mat (P := q) (f := fun x => x.1 * x.2) total

/-- A product is implemented as a rectangular array of dot products. -/
def mulM {f : X → Matrix m n F} {g : X → Matrix n k F}
    (hf : Cert F P f a) (hg : Cert F P g b)
    (h : ∀ x, P x → ∀ i j, ht (f x i j) ≤ s)
    (h' : ∀ x, P x → ∀ i j, ht (g x i j) ≤ t) :
    Cert F P (fun x => f x * g x)
      (mmCost (Fintype.card m) (Fintype.card n) (Fintype.card k)
        (Index.width m) (Index.width n) (Index.width k) a b s t) :=
  (hf.pair hg).thenDo (mulBody (s := s) (t := t)) (fun x hx => ⟨h x hx,h' x hx⟩)

end Cert
end BoundedRank
