import NR15.Tier.SyDeadline
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F]

def duration (A : ArrayIn F) (s : State F) (g : Mode F) (n : ℕ) :=
  min (if g.1 = 1 ∧ 0 < (coil s).1 then (coil s).1 else n)
    (min (scanTo A (time s) (left s) (first g) n A.1)
      (scanTo A (time s) (rolled s g) (last g) n A.1))

theorem Legal.duration_eq (q : Legal A s g d) (a : d < n) :
    d ≤ duration A s g n ∧ (d = duration A s g n ↔ Event A s g d) := by
  obtain ⟨u,v⟩ := q.one.deadline a.le (by unfold first;split_ifs <;> decide)
  obtain ⟨y,z⟩ := q.two.deadline a.le (by unfold last;split_ifs <;> decide)
  rw [or_iff_right a.ne] at v z
  have h : d ≤ (if g.1 = 1 ∧ 0 < (coil s).1 then (coil s).1 else n) := by
    split
    · exact q.valid (by assumption)
    exact a.le
  have j : (d = if g.1 = 1 ∧ 0 < (coil s).1 then (coil s).1 else n) ↔ opens s g d := by
    rw [opens,expires]
    split <;> simp [*,a.ne]
  unfold duration
  rw [Event,← j,← v,← z]
  refine ⟨le_min h (le_min u y),?_⟩
  omega

theorem Legal.after_eq (q : Legal A s g d) (a : d < n) (h : Event A s g d) :
    step s g d = step s g (duration A s g n) := by rw [← (q.duration_eq a).2.mpr h]

abbrev Ticket (F : Type) := State F × Mode F × ℕ
def ticket (A : ArrayIn F) (s : State F) (n : ℕ) : Ticket F :=
  let m := mode A s
  (s,m,duration A s m n)

theorem Pick.ticket_eq (w : Pick A s g) :
    ticket A s n = (s,g,duration A s g n) := by
  unfold ticket
  rw [w.unique (choose A s)]

end NR15.Solo
