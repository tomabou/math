import NR15.Tier.PanelPay
import NR15.Tier.Spread
/-! Apply arbitrary tests to a sparse family with constant-time access.
The operand program need not materialize the full family matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Feed
open NR53 NR15.Rect Trim
variable {F S : Type} [Field F] [DecidableEq F] {I : Type*}

abbrev Input (F S : Type) := (ℕ × ℕ) × Grid F × Ids × S × Builder.Palette
abbrev h (x : Input F S) := x.1.1
abbrev d (x : Input F S) := x.1.2
abbrev G (x : Input F S) := x.2.1
abbrev J (x : Input F S) := x.2.2.1
abbrev s (x : Input F S) := x.2.2.2.1
abbrev c (x : Input F S) := x.2.2.2.2
abbrev m (x : Input F S) := (c x).1.1
abbrev n (x : Input F S) := (J x).1
abbrev rate (x : Input F S) := Panel.rate (d x) (h x) (n x)
abbrev table (Q : S → Grid F) (x : Input F S) := (J x,Q (s x),c x)
abbrev run (Q : S → Grid F) (x : Input F S) := Trim.run (G x) (d x) (table Q x)
abbrev blank (S : Type) := fun _ : S => fun _ _ : ℕ => (0:F)

variable (x : I → Input F S) (p : ∀ i, 0 < h (x i)) (b : ∀ i, m (x i) ≤ h (x i))
  (Q : S → Grid F) (q : Fixed F (fun w : (S × ℕ) × ℕ => Q w.1.1 w.1.2 w.2))

include p in
theorem budget : Budget (fun i => rate (x i)) := by
  intro i
  have a : (1:ℝ) ≤ h (x i) := by exact_mod_cast p i
  exact (one_le_mul_of_one_le_of_one_le (a.trans (le_add_of_nonneg_left (by positivity)))
    (a.trans (le_add_of_nonneg_left (by positivity)))).trans (Panel.area (p i))

include p b in
theorem area : Trim.Area (fun i => d (x i)) (fun i => table Q (x i)) (fun i => rate (x i)) := by
  have e (i) (r t : ℕ) (v : r ≤ d (x i) + h (x i)) (w : t ≤ n (x i) + h (x i)) :=
    Wire.GridOp.grid (m:=d (x i)+h (x i)) (t:=n (x i)+h (x i)) (T:=rate (x i))
      (by have := p i;omega) (by have := p i;omega) (by push_cast;exact Panel.area (p i)) v w
  have a i := e i (d (x i)) (m (x i)) (Nat.le_add_right ..) ((b i).trans (Nat.le_add_left ..))
  have b i := e i (m (x i)) (n (x i)) ((b i).trans (Nat.le_add_left ..)) (Nat.le_add_right ..)
  exact ⟨fun i => (a i).1,fun i => (a i).2.1,fun i => (b i).2.1,
    fun i => (a i).2.2,fun i => (b i).2.2,fun i => (Panel.room (a:=d (x i)) (c:=n (x i)) (p i)).2.2⟩

include q in
theorem fixed_piece {A : Type} {g : A → Grid F} {r j k : A → ℕ} {u : A → S}
    (fg : Fixed F g) (fr : Fixed F r) (fj : Fixed F j) (fk : Fixed F k) (fu : Fixed F u) :
    Fixed F (fun a => piece (g a) (Q (u a)) (r a) (j a) (k a)) := by
  apply Fixed.by_test (t:=fun a => k a = 0) (fk.eq (Fixed.num 0)) (Fixed.lit 0)
  exact ((fg.get fr).get fk).mul (((fu.pair fj).pair fk).seq q)

end NR15.Tier.Feed
