import FastLDMI.Execution.Rows.Access

/-! # Representation change through a reverse sweep, including the full time -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

variable {V A B C D : Type}

/-- `f` translates an output for the proof only. -/
def Mirrors (f : A → B) (x : Pulse A) (y : Pulse B) : Prop :=
  f x.val = y.val ∧ x.time = y.time

theorem Mirrors.bind {f : A → B} {g : C → D} {x : Pulse A} {y : Pulse B}
    {p : A → Pulse C} {q : B → Pulse D} (h : Mirrors f x y)
    (k : ∀ a, Mirrors g (p a) (q (f a))) : Mirrors g (x >>= p) (y >>= q) := by
  obtain ⟨v,t⟩ := k x.val
  rw [h.1] at v t
  exact ⟨v,by rw [bind_time,bind_time,h.2,t]⟩

/-- The input lists have the same cells and order. The only difference
may be a proof on each address, erased by `e`. -/
theorem sweep (e : C → D) (f : A → B) (p : D → A → Pulse A)
    (q : C → B → Pulse B) (k : ∀ a x, Mirrors f (p (e a) x) (q a (f x)))
    (s : List C) (u : A) :
    Mirrors f (roll (s.map e) ref u p) (roll s ref (f u) q) := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    have g := k i (roll (l.map e) ref u p).val
    rw [ih.1] at g
    simp only [List.map_cons,roll,ref_val,Mirrors,ref_time,ih.2,g.1,g.2,and_self]

end
end FastLDMI.Global.Slate.Rows

