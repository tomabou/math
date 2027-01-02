import NR15.Flag.LaxAhead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lax
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR15.Height NR15.Tier.Track Finset Classical
variable {F I : Type} [Field F] {κ : Archive F I} {k : ℕ}
  {a b d : Slip F I} {xs ys zs : List (Slip F I)} {S : Set I}
  {u v : ℕ → Option ℤ} {g : I → Option ℤ → Prop}
  {q : Option ℤ} {m l : ℤ} {i : I}

variable {f : Set I → I → Prop}

def score (f : Set I → I → Prop) : List (Slip F I) → ℕ
  | [] => 0
  | a::xs => score f xs + if f a.domain a.center then 1 else 0

variable [DecidableEq I]

theorem score_insert (a : Slip F I) (xs : List (Slip F I)) :
    score f (Fold.insert a xs) ≤ score f (a::xs) := by
  cases xs with
  | nil => exact le_rfl
  | cons b xs =>
    rw [Fold.insert]
    split
    · rw [score,score]
      exact Nat.le_add_right _ _
    exact le_rfl

theorem score_fold (xs : List (Slip F I)) :
    score f (Fold.fold xs) ≤ score f xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [Fold.fold]
    exact (score_insert _ _).trans (by rw [score,score];exact Nat.add_le_add_right ih _)

open NR53.Repair.Actual NR53.Branched
variable {n : ℕ} [NeZero n] {K K' : Replace.Packet F} {L : List (Slip F (Fin n))}
  {v₀ : Set (Fin n) → Fin n → Prop}

def picked (K : Replace.Packet F) (v₀ : Set (Fin n) → Fin n → Prop) :=
  (range K.1).filter (fun k => v₀ (Old.area n K k) (Old.pin n K k))

theorem score_eq (h : Read (orderTag n K) 0 L) (v₀ : Set (Fin n) → Fin n → Prop) :
    score v₀ L = ((range L.length).filter fun k => v₀ (Old.area n K k) (Old.pin n K k)).card := by
  induction L with
  | nil => simp [score]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    have w : (K.2.1.2 xs.length).1 = a.center.val := h.1.pin
    have x : Old.pin n K xs.length = a.center := by simp [Old.pin,w]
    have y : Old.area n K xs.length = a.domain := Set.ext h.1.area
    rw [score,ih h.2,List.length_cons,range_add_one,filter_insert,x,y]
    by_cases b : v₀ a.domain a.center
    · rw [ite_eq_left b,ite_eq_left b,card_insert_of_notMem (by simp)]
    rw [ite_eq_right b,ite_eq_right b,add_zero]

theorem score_le (h : Reduce.Stack n K L) (s : Reduce.Stack n K' (Fold.fold L))
    (v₀ : Set (Fin n) → Fin n → Prop) : (picked K' v₀).card ≤ (picked K v₀).card := by
  unfold picked
  rw [s.1,h.1,← score_eq s.2 v₀,← score_eq h.2 v₀]
  exact score_fold L
end NR15.Flag.Lax
