import FastLDMI.Arms.Emit
set_option maxHeartbeats 900000

/-! # Selecting the last pair of every occupied prefix -/
open Finset LDMI Sum Matrix
namespace FastLDMI.Arms.Emit
open FastLDMI.Micro

variable {T I G L A V K : Type} [Field K] [DecidableEq K] {n : ℕ}

def any [Fintype V] {f : A × V → Bool} (d : Axis V) (p : Code K n f) :
    Code K (5+d.len*(n+12)) (fun x => decide (∃ i, f (x,i))) := by
  refine Code.asFunction (Code.cap (Code.fold d (.atom (.flag false))
    ((Code.right K (A × V) Bool).disj (p.fst Bool))) ?_) ?_
  · simp only [Atom.time]; ring_nf; omega
  intro x
  have fold (l : List V) (b : Bool) :
      l.foldl (fun a i => a || f (x,i)) b ↔ b ∨ ∃ i ∈ l, f (x,i) := by
    induction l generalizing b with
    | nil => simp
    | cons i l ih =>
      simp only [List.foldl_cons,ih,Bool.or_eq_true,List.mem_cons,or_assoc]
      grind
  exact Bool.eq_iff_iff.mpr (by simp [fold,d.contains])

variable (K : Type) [Field K] [DecidableEq K]
    (tt : Axis T) (ii : Axis I) (gg : Axis G) (ll : Axis L)

abbrev Choice (G L : Type) := Data G L × Finset L

variable [DecidableEq G] [DecidableEq L] [Fintype L]

def better : Code K 150 (fun x : (Choice G L × L) × L =>
    decide (x.2 ∈ x.1.1.2 ∧ x.1.1.1.1 x.2 = x.1.1.1.1 x.1.2 ∧
      x.1.1.1.2 x.1.2 < x.1.1.1.2 x.2)) := by
  let q := Code.input K ((Choice G L × L) × L)
  let i := q.first.last
  let j := q.last
  let g := q.first.first.first.first
  let a := q.first.first.first.last
  refine Code.asFunction (Code.cap ((q.first.first.last.mem ll j).conj
    (((g.atIdx ll j).index gg (g.atIdx ll i)).conj
      ((a.atIdx ll i).binary (a.atIdx ll j) .less))) ?_) ?_
  · simp only [Atom.time]; omega
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

def select : Code K (300*(ll.len+1)^2)
    (fun x : Choice G L => (track x.1).top x.2) := by
  let q := Code.input K (Choice G L × L)
  refine Code.asFunction (Code.cap (Code.mask ll ((q.first.last.mem ll q.last).conj
    ((any ll (better K gg ll)).negate))) ?_) ?_
  · simp only [Atom.time]; ring_nf; omega
  intro x
  ext i
  simp [Track.mem_top,track]

variable [Fintype I] [DecidableEq T] [DecidableEq I]

abbrev Masks (T I L : Type) := L → Finset (Axes T I)

def decode (p : Masks T I L) (s : Finset L) : Finset I :=
  univ.filter fun i => ∃ x, x ∈ s ∧ inr (inl i) ∈ p x

def recover : Code K (120*(ii.len+1)*(ll.len+1))
    (fun x : Masks T I L × Finset L => decode x.1 x.2) := by
  let q := Code.input K (((Masks T I L × Finset L) × I) × L)
  let i := q.first.last
  let j := q.last
  let v := (i.inl I).inr T
  let row := q.first.first.first.atIdx ll j
  let both := (q.first.first.last.mem ll j).conj (row.mem (axis tt ii) v)
  refine Code.asFunction (Code.cap (Code.mask ii (any ll both)) ?_) ?_
  · simp only [Atom.time]; ring_nf; omega
  intro x; ext i; simp [decode]

end FastLDMI.Arms.Emit
