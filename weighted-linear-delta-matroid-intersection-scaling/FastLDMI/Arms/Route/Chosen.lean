import FastLDMI.Arms.Route.Buffer

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K]
    {B : Mat (Axes T I) K} {l r : T} {live t : Finset T}
    {a b : Finset I} {s u : Finset (I ⊕ I)}

open Blocking MM
noncomputable section

variable {tt : Axis T} {ii : Axis I} {Z : List (Pair I)}
    {n m k b' : ℕ} {D : Splitter (Pair I) K}

/-! # Finishing a fixed terminal mask of size two -/

variable [DecidableEq K]

def setupFee (tt : Axis T) (ii : Axis I) (B : Mat (Axes T I) K)
    (t : Finset T) (l r : T) :=
  (openList tt t).cost+(openList (ii.sum ii) univ).cost+
    (copyTable ii B).cost+(copyRow ii B l).cost+(copyRow ii B r).cost+
    steps [.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,
      .read,.jump,.read,.jump,.read,.jump,.read,.jump,.write]

def finishFee (ii : Axis I) (Z : List (Pair I)) :=
  (Blocking.Emit.Seq.count Z).cost+(close ii Z).cost+
    steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.write]

inductive Finish (tt : Axis T) (ii : Axis I) (B : Mat (Axes T I) K)
    (D : Splitter (Pair I) K) (t : Finset T) : Finset I → ℕ → Prop
  | run {l r Z k} : (openList tt t).value = [l,r] →
      Search (ii.sum ii) hub (interior B) D univ (source B l) (source B r) Z k →
      Finish tt ii B D t (close ii Z).value (setupFee tt ii B t l r+k+finishFee ii Z)

omit [Fintype T] in
theorem Finish.same (p : Finish tt ii B D t a n) (q : Finish tt ii B D t b m)
    (e : Determined D) : a = b ∧ n = m := by
  cases p with
  | run v f =>
    cases q with
    | run y g =>
      obtain ⟨rfl,h⟩ := List.cons.inj (v.symm.trans y)
      obtain rfl := (List.cons.inj h).1
      obtain ⟨rfl,rfl⟩ := f.same g e
      exact ⟨rfl,rfl⟩

omit [DecidableEq K] in
theorem setup_price (tt : Axis T) (ii : Axis I) (B : Mat (Axes T I) K)
    (t : Finset T) (l r : T) :
    setupFee tt ii B t l r ≤ 120*(Fixed.width T I)^2 := by
  have x := (openList_spec tt t).2
  have y := (openList_spec (ii.sum ii) univ).2
  have u := (copied_table ii B).2
  have v := (copied_row ii B l).2
  have z := (copied_row ii B r).2
  simp only [Pair,Fintype.card_sum] at u v z y
  simp only [setupFee,steps,List.length_cons,List.length_nil,Fixed.width_eq]
  nlinarith

omit [Field K] [DecidableEq T] [Fintype T] in
theorem finish_price (ii : Axis I) (w : Z.Nodup) :
    finishFee ii Z ≤ 60*(Fintype.card (Pair I)+1)^2 := by
  have k : Z.length ≤ Fintype.card (Pair I) :=
    (List.toFinset_card_of_nodup w).symm.le.trans (card_le_univ _)
  have u := (close_spec ii w).2
  simp only [finishFee,Blocking.Emit.Seq.count_eq,steps,List.length_cons,List.length_nil]
  simp only [Pair,Fintype.card_sum] at k u ⊢
  nlinarith

omit [DecidableEq K] in
theorem pair_width (T I : Type) [Fintype T] [Fintype I] :
    Fintype.card (Pair I)+1 ≤ Fixed.width T I := by
  simp only [Fixed.width,Axes,Pair,Fintype.card_sum]
  omega

theorem finish (tt : Axis T) (ii : Axis I) (c : Neutral B) (v : Alt B)
    (x : Splits hub (interior B) D b') (g : Fintype.card (Pair I) ≤ 2^k)
    (m : t.card = 2) : ∃ a n, Finish tt ii B D t a n := by
  have z := length_order tt t
  obtain ⟨l,r,h⟩ := List.length_eq_two.mp (z.trans m)
  obtain ⟨_,_,p⟩ := search (ii.sum ii) (clean_inside c v) x
    ((card_univ).le.trans g) (source B l) (source B r)
  exact ⟨_,_,.run ((openList_spec _ _).1.trans h) p⟩

theorem Finish.correct (p : Finish tt ii B D t a n) (c : Neutral B) (v : Alt B)
    (x : Splits hub (interior B) D b') (g : Fintype.card (Pair I) ≤ 2^k)
    (m : t ⊆ live) (w : Reg B (axes t b)) :
    Query.Selected B live 1 t a 1 ∧
      n ≤ (budget b' k+46000)*(Fixed.width T I)^2 := by
  cases p with
  | @run l r Z i j z =>
    rw [(openList_spec _ _).1] at j
    have y := order_nodup tt t
    rw [j] at y
    have o : l ≠ r := by simpa using y
    have d := order_set tt t
    rw [j] at d
    simp only [List.toFinset_cons,List.toFinset_nil] at d
    obtain ⟨q,h,s⟩ := z.correct (clean_inside c v) x (card_univ.le.trans g)
    rw [card_univ] at s
    constructor
    · rw [(close_spec ii q).1]
      rw [← d] at w m ⊢
      exact h.selected c v o m w
    have u := Nat.pow_le_pow_left (pair_width T I) 2
    have e := (finish_price ii q).trans (Nat.mul_le_mul_left _ u)
    have d' := s.trans (Nat.mul_le_mul_left _ u)
    have k := setup_price tt ii B t l r
    ring_nf at k e d' ⊢
    omega

end
end FastLDMI.Arms.Route
