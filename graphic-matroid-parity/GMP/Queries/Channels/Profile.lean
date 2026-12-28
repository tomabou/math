import GMP.Queries.Channels.Source

/-!
# From a scalar correction to the two graph potentials

A single scalar function suffices for changes of the tour and for
linear combinations of earlier pivot columns. Its restriction to
each current interval is constant. Split the sum over the row's
coordinates at the two graph ends.
-/

namespace GMP.Queries.Channels

open Anchor (Item Entry Guide Tuple Request tokens Within Cuts Respects)
open Keys (Bit)

def contacts (xs ys : List ℕ) := Tour.query false id xs ys
def sumOn (f : ℕ → Bit) (xs : List ℕ) := (xs.map f).sum

def Only {R : Type} (c : ℕ) (r : R → Bit) (x : Item R) :=
  if x.1 = c then r x.2 else 0

def Flat (D : Cuts) (c L : ℕ) (f : ℕ → Bit) :=
  ∀ i < L, ∀ j < L, Respects D c i j → f i = f j

variable {R : Type} {c L h d b : ℕ} {P : Item R → Prop} {D : Cuts} {f : ℕ → Bit}
  {g : Guide R d} {r : R → Bit} {x : Item R} {y : Request b} {j : Tuple (d+1)}
  {t : R → List ℕ}

def Lift (D : Cuts) (c L : ℕ) (t : R → List ℕ) (ys : List ℕ)
    (P : Item R → Prop) (r : R → Bit) :=
  ∃ f, Flat D c L f ∧
    ∀ i, P (c,i) → r i = contacts (t i) ys + sumOn f (t i)

theorem Flat.total (a : Flat D c L f) {xs zs : List ℕ}
    (e : List.Forall₂ (Respects D c) xs zs)
    (l : ∀ i ∈ xs, i < L) (v : ∀ i ∈ zs, i < L) : sumOn f xs = sumOn f zs := by
  induction e with
  | nil => rfl
  | cons e _ ih =>
    rw [List.forall_mem_cons] at l v
    unfold sumOn at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,a _ l.1 _ v.1 e,ih l.2 v.2]

def endValue (f : ℕ → Bit) (c : ℕ) (u : Entry R d) (b : Bool) :=
  if u.2.1.1 = c then sumOn f (tokens d (Anchor.side u b)) else 0

theorem Flat.agree (a : Flat D c L f) {u v : Entry R d} {b e : Bool}
    (eq : Anchor.Equivalent D u v b e)
    (hu : Within (d+1) u.2.2 L) (hv : Within (d+1) v.2.2 L) :
    endValue f c u b = endValue f c v e := by
  obtain ⟨s,_,k⟩ := eq
  simp only [endValue,← s]
  split
  · next h =>
      rw [h] at k
      exact a.total k (fun i m => hu i (Anchor.side_mem m)) (fun i m => hv i (Anchor.side_mem m))
  · rfl

theorem endSum (f : ℕ → Bit) {u : Entry R d} (e : u.2.1.1 = c) :
    sumOn f (tokens (d+1) u.2.2) = endValue f c u false+endValue f c u true := by
  simp [endValue,e,Anchor.side,sumOn,tokens,Keys.leaves]

end GMP.Queries.Channels
