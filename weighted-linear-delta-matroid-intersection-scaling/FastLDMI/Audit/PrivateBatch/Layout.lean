import FastLDMI.Audit.PrivateBatch.Log

/-! # Disjoint, ordered occurrences of actual worker tapes -/

namespace FastLDMI.Audit.PrivateBatch
open Subcalls Numeric Numeric.Dynamic
noncomputable section

variable {A B C O U V X I : Type} {n : ℕ}


inductive Layout (w : O → CellOrigin.Isolated.Trace B) : List O → Tape → Prop
  | empty (k) : Layout w [] k
  | cons (k) (j) {i l} (tail : Layout w i l) :
      Layout w (j :: i) (k ++ (w j).items.map item ++ l)

variable {w : O → CellOrigin.Isolated.Trace B} {i j : List O} {l r : Tape}

theorem Layout.prepend (h : Layout w i l) (k : Tape) : Layout w i (k ++ l) := by
  cases h with
  | empty => exact .empty _
  | cons k₀ z t =>
    simpa only [List.append_assoc] using Layout.cons (k ++ k₀) z t

theorem Layout.link (h : Layout w i l) (b : Layout w j r) :
    Layout w (i ++ j) (l ++ r) := by
  induction h with
  | empty k => exact b.prepend k
  | cons k z t ih =>
    simpa only [List.cons_append,List.append_assoc] using Layout.cons k z ih

theorem Layout.finish (h : Layout w i l) (k : Tape) : Layout w i (l ++ k) := by
  simpa only [List.append_nil] using h.link (.empty k)

theorem Layout.interval (h : Layout w i l) {z : O} (e : z ∈ i) :
    ∃ a b, l = a ++ (w z).items.map item ++ b := by
  induction h with
  | empty => simp at e
  | cons k x g ih =>
    rcases List.mem_cons.mp e with eq | rest
    · subst z
      exact ⟨_,_,rfl⟩
    · obtain ⟨a,b,t⟩ := ih rest
      exact ⟨k ++ (w x).items.map item ++ a,b,by rw [t];simp only [List.append_assoc]⟩

theorem Layout.covered (h : Layout w i l) :
    (i.map fun z => (w z).time).sum ≤ elapsed l := by
  induction h with
  | empty => exact Nat.zero_le _
  | cons k x t ih =>
    rw [List.map_cons,List.sum_cons,append,append,mapped]
    exact Nat.add_le_add (Nat.le_add_left _ _) ih

def Visible (w : O → CellOrigin.Isolated.Trace B) (p : Book O A) :=
  Layout w p.calls p.tape

theorem Visible.paid (p : Pulse A) : Visible w (paid p) := .empty _

theorem Visible.send (z : O) : Visible w (send w z) := by
  simpa only [List.nil_append,List.append_nil] using
    (Layout.cons [] z (Layout.empty (w:=w) []))

theorem Visible.seq {p : Book O A} (a : Visible w p)
    {f : A → Book O C} (b : ∀ x, Visible w (f x)) : Visible w (p >>= f) :=
  Layout.link (Layout.finish a (units [.jump])) (b p.val)

theorem Visible.cases (o : Option A) {f : Unit → Book O C} {g : A → Book O C}
    (h : Visible w (f ())) (k : ∀ x, Visible w (g x)) :
    Visible w (branch o f g) := by
  cases o with
  | none => exact Layout.prepend h (units [.tag,.branch,.load])
  | some a => exact Layout.prepend (k a) (units [.tag,.branch,.load])


end
end FastLDMI.Audit.PrivateBatch
