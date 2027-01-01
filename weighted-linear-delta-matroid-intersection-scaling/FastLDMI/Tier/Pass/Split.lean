import FastLDMI.Tier.Pass.Order

/-! # Stable separation of commuting groups -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Pulse
noncomputable section
variable {I A B : Type} {m n k : ℕ} {i j : Fin k}
    {f g t : Fin k → A → A} {s : Fin k → B → B} {p q : Fin k → Prop}


theorem down_split (a : ∀ i x, f i x = g i (t i x))
    (b : ∀ i j, i < j → Function.Commute (t i) (g j))
    (d : m ≤ k) (x : A) :
    down f m d x = down g m d (down t m d x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    let j : Fin k := ⟨m,d⟩
    rw [down_step _ j,ih j.isLt.le,a,down_commute _ _ _ (fun i h => b i j h)]
    rfl

theorem up_split (a : ∀ i x, f i x = t i (g i x))
    (b : ∀ i j, i < j → Function.Commute (t i) (g j))
    (d : m ≤ k) (x : A) :
    up f m d x = up t m d (up g m d x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let j : Fin k := ⟨m,d⟩
    rw [up_step _ j,ih j.isLt.le,a,← up_commute _ _ _ (fun i h => b i j h)]
    rfl

def Reorder (p q : Fin k → Prop) (f : Fin k → A → A) :=
  ∀ i j, i < j → q i → p j → Function.Commute (f i) (f j)

variable [DecidablePred p] [DecidablePred q]

theorem Reorder.swap (a : Reorder p q f) (i j : Fin k) (d : i < j) :
    Function.Commute (keep q f i) (keep p f j) := by
  by_cases u : q i
  · rw [keep_true u]
    by_cases v : p j
    · rw [keep_true v]; exact a i j d u v
    rw [keep_false v]; exact fun _ => rfl
  rw [keep_false u]; exact fun _ => rfl

theorem Reorder.down (a : Reorder p q f) (v : ∀ i x, t i x = keep p f i (keep q f i x))
    (d : m ≤ k) (x : A) :
    down t m d x = down (keep p f) m d (down (keep q f) m d x) :=
  down_split v a.swap d x

theorem Reorder.up (a : Reorder p q f) (v : ∀ i x, t i x = keep q f i (keep p f i x))
    (d : m ≤ k) (x : A) :
    up t m d x = up (keep q f) m d (up (keep p f) m d x) :=
  up_split v a.swap d x

end
end FastLDMI.Tier.Pass
