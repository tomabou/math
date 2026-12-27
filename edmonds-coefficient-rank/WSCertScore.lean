import WSFormula
import WSTuples

/-!
# Observation score, costed

For each fixed polynomial the compiled code loops over all tuples of its
arity, checks their order, reads the selected entries, and evaluates its
scalar expression. The only finite list unrolled here is fixed by the
coefficient rank bound before any input dimensions are given.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
open scoped Classical
variable {F X : Type} [Field F] [Height F] {d n H : ℕ}

/-- Addressing a block-array entry uses two label reads from the tuple
and two internal positions fixed by the observation. -/
def addressCost (d a r : ℕ) :=
  a + (r+(d+1)+1 + (r+(d+1)+1) + 1) + 1

def scalarCost (t : Test d) (H a r : ℕ) :=
  (Formula.ofPoly t.poly).cost (addressCost d a r) H

def contributionCost (t : Test d) (H a r : ℕ) :=
  strictCost t.arity r + (scalarCost t H a r + scalarCost t H a r + 5) + 2

def tallyCost (t : Test d) (n H : ℕ) :=
  tupleCost n t.arity (contributionCost t H)

def certNonzero [Carrier F X] {P : X → Prop} {a r : ℕ}
    {D : X → Data d n F} (t : Test d) (hD : Cert F P D a)
    (h : ∀ x, P x → ∀ i, ht (D x i) ≤ H) (f : X → Fin t.arity → Fin n)
    (hf : ∀ i, Cert F P (fun x => f x i) r) :
    Cert F P (fun x => nonzero t (D x) (f x))
      (scalarCost t H a r + scalarCost t H a r + 5) := by
  let E (x : X) := D x ∘ push (f x)
  have read (i : Entry d t.arity) :
      Cert F P (fun x => E x i) (addressCost d a r) :=
    hD.read (((hf i.1.1).pair (Cert.fin i.1.2)).pair ((hf i.2.1).pair (Cert.fin i.2.2)))
  have small (x : X) (hx : P x) (i : Entry d t.arity) : ht (E x i) ≤ H := h x hx _
  let tree := Formula.ofPoly t.poly
  have eval : Cert F P (fun x => onData (E x) t.poly) (scalarCost t H a r) :=
    (tree.cert (D := E) read small).congr (by intro x _; simp [tree])
  have size (x : X) (hx : P x) : ht (onData (E x) t.poly) ≤ scalarCost t H a r := by
    simpa only [tree,Formula.poly_ofPoly]
      using tree.height_bound (addressCost d a r) (small x hx)
  exact ((eval.isZero size).branch (Cert.num 0) (Cert.num 1)).congr
    (by
      intro x _
      by_cases hz : onData (D x ∘ push (f x)) t.poly = 0 <;> simp [nonzero,E,hz])

def certTally (t : Test d) :
    Cert F (fun D : Data d n F => ∀ i, ht (D i) ≤ H)
      (tally t) (tallyCost t n H) := by
  refine certTuples (t := contribution t) (c := contributionCost t H) ?_
  intro X _ P D a hD h f r hf
  let lit := certNonzero t hD h f hf
  exact ((certStrict (f := f) hf).branch
    (lit.restrict (fun _ hx => hx.1)) (Cert.num 0)).congr
      (by intro x _; simp [contribution])

def listCost (n H : ℕ) : List (Test d) → ℕ
  | [] => 1
  | t :: l => tallyCost t n H + listCost n H l + 1

def scoreCost (s : Budget d) (n H : ℕ) := listCost n H s.2.toList

def certList (l : List (Test d)) :
    Cert F (fun D : Data d n F => ∀ i, ht (D i) ≤ H)
      (fun D => (l.map (fun t => tally t D)).sum) (listCost n H l) := by
  induction l with
  | nil => exact (Cert.num 0).congr (by simp)
  | cons t l ih =>
    exact ((certTally t).plus ih).congr (by intro D _; simp)

def certScore (s : Budget d) (H : ℕ) :
    Cert F (fun D : Data d n F => ∀ i, ht (D i) ≤ H) (score s) (scoreCost s n H) :=
  (certList s.2.toList).congr
    (by intro D _; rw [score_eq]; exact Finset.sum_map_toList _ _)

section Polynomial
variable {size N B A R : X → ℕ}

theorem pbound_addressCost (d : ℕ) (ha : PBound size A) (hr : PBound size R) :
    PBound size (fun x => addressCost d (A x) (R x)) := by
  have row := (hr.add (.const (d+1))).add (.const 1)
  exact (ha.add ((row.add row).add (.const 1))).add (.const 1)

theorem pbound_scalarCost (t : Test d) (hb : PBound size B)
    (ha : PBound size A) (hr : PBound size R) :
    PBound size (fun x => scalarCost t (B x) (A x) (R x)) :=
  (Formula.ofPoly t.poly).pbound_cost (pbound_addressCost d ha hr) hb

theorem pbound_contributionCost (t : Test d) (hb : PBound size B)
    (ha : PBound size A) (hr : PBound size R) :
    PBound size (fun x => contributionCost t (B x) (A x) (R x)) := by
  have val := pbound_scalarCost t hb ha hr
  exact ((pbound_strictCost t.arity hr).add ((val.add val).add (.const 5))).add (.const 2)

theorem pbound_tallyCost (t : Test d) (hn : PBound size N) (hb : PBound size B) :
    PBound size (fun x => tallyCost t (N x) (B x)) :=
  pbound_tupleCost t.arity (C := fun x => contributionCost t (B x)) hn
    (fun ha hr => pbound_contributionCost t hb ha hr)

theorem pbound_listCost (l : List (Test d)) (hn : PBound size N) (hb : PBound size B) :
    PBound size (fun x => listCost (N x) (B x) l) := by
  induction l with
  | nil => exact .const 1
  | cons t l ih => exact ((pbound_tallyCost t hn hb).add ih).add (.const 1)

theorem pbound_scoreCost (s : Budget d) (hn : PBound size N) (hb : PBound size B) :
    PBound size (fun x => scoreCost s (N x) (B x)) :=
  pbound_listCost s.2.toList hn hb

end Polynomial
end BoundedRank.WS
