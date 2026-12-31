import Rank2.UniformForest.Admit
import Rank2.Forest.QueuePlan

/-! The decision program sorts the complete list of components by
their sizes. It does not manipulate field registers in this step. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

open List.MergeSort.Internal QueueOrder
variable {x : A K} {f₀ : I → I → Code A Flag} {cmp₀ : I → I → Bool}

theorem merged (hf : ∀ i j, Reads h (f₀ i j) x (cmp₀ i j))
    (d : ℕ) (l u : List I) (hd : l.length+u.length ≤ d) :
    Neutral h (zipper f₀ d l u) x (l.merge u cmp₀) := by
  induction d generalizing l u with
  | zero =>
    have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
    rw [zipper,hl,List.nil_append,List.nil_merge]
    exact Neutral.label ..
  | succ d ih =>
    match l,u with
    | [],u =>
      rw [zipper,List.nil_merge]
      exact Neutral.label ..
    | i::l,[] =>
      rw [zipper,List.merge_right]
      · exact Neutral.label ..
      simp
    | i::l,j::u =>
      rw [zipper,List.merge]
      refine Neutral.branch (hf i j) ?_
      by_cases he : cmp₀ i j = true
      · rw [ite_eq_left he,ite_eq_left he]
        exact (ih l (j::u) (by simp only [List.length_cons] at *;omega)).bind (Neutral.label ..)
      rw [ite_eq_right he,ite_eq_right he]
      exact (ih (i::l) u (by simp only [List.length_cons] at *;omega)).bind (Neutral.label ..)

theorem sorted (hf : ∀ i j, Reads h (f₀ i j) x (cmp₀ i j))
    (d : ℕ) (l : List I) (hd : l.length ≤ 2^d) :
    Neutral h (order f₀ d l) x (l.mergeSort cmp₀) := by
  induction d generalizing l with
  | zero =>
    rw [order]
    match l with
    | [] | [_] => simp;exact Neutral.label ..
    | _::_::_ => simp at hd
  | succ n ih =>
    match l with
    | [] | [_] => rw [order]; simp;exact Neutral.label ..
    | i::j::l =>
      rw [order,List.mergeSort]
      rw [pow_succ] at hd
      let t := splitInTwo ⟨i::j::l,rfl⟩
      have h₁ := t.1.2
      have h₂ := t.2.2
      have hu : t.1.1.length+t.2.1.length = (i::j::l).length := by omega
      have ha := ih t.1.1 (by omega)
      have hb := ih t.2.1 (by omega)
      refine ha.bind (hb.bind ?_)
      exact merged hf _ _ _ (by rw [List.length_mergeSort,List.length_mergeSort,hu])

theorem seats_sorted (Y : Memory m p) :
    (seats Y).mergeSort (QueueOrder.cmp Y) = seats Y := by
  apply List.mergeSort_of_pairwise
  refine (@Online.pairwise_ordered _ (orderKey Y) Finset.univ).imp ?_
  intro a b h
  apply decide_eq_true
  by_contra! he
  have hb : Address.key (ticket Y b).1 < Address.key (ticket Y a).1 := he
  exact (Address.mul_mono hb (ticket Y b).2 (ticket Y a).2).not_ge h.le

end Queue
end Rank2.UniformForest
