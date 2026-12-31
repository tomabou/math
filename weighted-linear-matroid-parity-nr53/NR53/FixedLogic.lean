import NR53.Argmax

/-! Derived scalar Boolean tests. In particular, comparisons of
integer equality require two ordered comparisons in the model. -/
set_option autoImplicit false
namespace NR53.Fixed
variable {X F : Type} [Field F] [DecidableEq F] {p q : X → Bool} {a b : X → ℤ}

theorem neg (h : Fixed F p) : Fixed F (fun x => !(p x)) :=
  (h.branch (.bit false) (.bit true)).congr (fun x => by cases p x <;> rfl)

theorem both (h : Fixed F p) (g : Fixed F q) : Fixed F (fun x => p x && q x) :=
  (h.branch g (.bit false)).congr (fun x => by cases p x <;> rfl)

theorem either (h : Fixed F p) (g : Fixed F q) : Fixed F (fun x => p x || q x) :=
  (h.branch (.bit true) g).congr (fun x => by cases p x <;> rfl)

theorem xor (h : Fixed F p) (g : Fixed F q) : Fixed F (fun x => p x ^^ q x) :=
  (h.branch g.neg g).congr (fun x => by cases p x <;> cases q x <;> rfl)

theorem sameInt (h : Fixed F a) (g : Fixed F b) :
    Fixed F (fun x => decide (a x = b x)) := by
  apply ((h.le g).both (g.le h)).congr
  intro x
  simp [le_antisymm_iff]

theorem asInt {i : X → ℕ} (h : Fixed F i) : Fixed F (fun x => (i x:ℤ)) :=
  (h.scale (.int 1)).congr (fun x => by simp)

theorem ofBool (h : Fixed F p) : Fixed F (fun x => if p x then 1 else (0:ℕ)) :=
  h.branch (.num 1) (.num 0)

end NR53.Fixed
