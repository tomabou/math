import FastLDMI.Blocking.Row

/-! A certificate for each prefix of the list of committed extensions. -/

namespace FastLDMI.Blocking.Root

variable {K : Type} [Field K] {n : ℕ} {s : Shape n}
  {u v w : Board K s} {L : List (Move s)}

inductive Plays (K : Type) [Field K] {n : ℕ} (s : Shape n) :
    Board K s → List (Move s) → Board K s → Prop where
  | nil (u : Board K s) : Plays K s u [] u
  | cons {u v : Board K s} {a : Move s} {L : List (Move s)}
      (ok : s.Can K u a) (rest : Plays K s (s.play K u a) L v) : Plays K s u (a::L) v

def Settled (K : Type) [Field K] {n : ℕ} (s : Shape n) (u : Board K s) (x : Fin n) :=
  Passed (s.flow K u.1) u.2 x

theorem Plays.keep (h : Plays K s u L v) (x : Fin n) (old : Settled K s u x) :
    Settled K s v x := by
  induction h with
  | nil => exact old
  | cons ok _ ih => exact ih (Passed.keep old (Shape.route_survives ok.1))

theorem Plays.consume (h : Plays K s u L v) :
    s.mass K v.1 + L.length*s.height ≤ s.mass K u.1 := by
  induction h with
  | nil => simp
  | @cons u v a t ok _ ih =>
    have z := Shape.consumes ok.1
    simp only [Shape.play] at ih
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem Plays.length_le (h : Plays K s u L v) : L.length ≤ s.size := by
  have q : 1 ≤ s.height := by cases s <;> simp [Shape.height]
  have e := h.consume.trans (Shape.mass_le _)
  exact (Nat.le_mul_of_pos_right _ q).trans (Nat.le_trans (Nat.le_add_left _ _) e)

theorem Plays.append {W : List (Move s)} (h : Plays K s u L v) (g : Plays K s v W w) :
    Plays K s u (L++W) w := by
  induction h with
  | nil => exact g
  | cons ok _ ih => exact .cons ok (ih g)

namespace Machine
variable {u : Machine K s} {x : Fin n} {z : Output K s} {M : ℕ}

theorem RowOK.settled (r : RowOK u x (List.finRange n) z M) :
    Settled K s z.value.1.board x := by
  cases h : z.value.2 with
  | none =>
    obtain ⟨eq,_,cleared⟩ := r.no h
    rw [eq]
    exact fun y => cleared y (List.mem_finRange _)
  | some a =>
    obtain ⟨e,can,eq,_⟩ := r.yes a h
    rw [eq,← e]
    exact Passed.chosen _ (Shape.route_survives can.1)

end Machine
end FastLDMI.Blocking.Root
