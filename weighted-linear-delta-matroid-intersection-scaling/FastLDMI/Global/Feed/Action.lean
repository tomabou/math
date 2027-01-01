import FastLDMI.Global.Delivery.Main

/-! # Pointwise semantics of a delivered stage -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}

def act (s : Stage V K) (x : V → K) :=
  let o := (s.core x).val
  fun i => if i ∈ s.keys then o.1 i else if i ∈ s.active then
    x i + (s.bands.map fun g => o.2 g.key * g.coeff i).sum else x i

def advance (l : Pack V K) (x : V → K) := l.foldl (fun y s => act s y) x

theorem advance_nil (x : V → K) : advance [] x = x := rfl

theorem advance_cons (s : Stage V K) (l : Pack V K) (x : V → K) :
    advance (s::l) x = advance l (act s x) := rfl

theorem advance_add (l r : Pack V K) (x : V → K) :
    advance (l++r) x = advance r (advance l x) := List.foldl_append

theorem image_col (s : Stage V K) (A : Matrix V W K) (j : W) :
    (s.image A).col j = act s (A.col j) := by
  ext i
  change s.image A i j = _
  by_cases p : i ∈ s.keys
  · simp only [Stage.image,of_apply,act,if_pos p]
  by_cases h : i ∈ s.active
  · simp only [Stage.image,of_apply,act,if_neg p,if_pos h]
    refine congrArg (A i j + ·) ?_
    unfold Stage.emit
    induction s.bands with
    | nil => rfl
    | cons d l ih =>
      simp only [List.map_cons,Shear.effects,List.sum_cons,add_apply,term,Shear.piece,
        of_apply,Stage.lift,strip,if_pos h] at ih ⊢
      rw [ih]
  simp only [Stage.image,of_apply,act,if_neg p,if_neg h]; rfl

theorem result_col (l : Pack V K) (A : Matrix V W K) (j : W) :
    (result l A).col j = advance l (A.col j) := by
  induction l generalizing A with
  | nil => rfl
  | cons s l ih =>
    rw [result,ih,image_col,advance_cons]

end
end FastLDMI.Global.Feed
