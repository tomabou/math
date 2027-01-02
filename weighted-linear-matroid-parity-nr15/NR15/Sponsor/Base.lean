import NR15.WP.Pin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}

/-- Positions outside this ordered set never need a token.
The sentinel for a local test with no dependency is the vertex itself. -/
structure DAG (S H : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) : Prop where
  sub : H ⊆ S
  length : ∀ i ∈ S, H.card < w i
  step : ∀ i ∈ S, ∀ k < w i, e i k ≠ i →
    e i k ∈ S ∧ e i k < i ∧ (i ∈ H ∨ e i k ∈ H)

def blank : Mem ℕ := fun _ => 0
def clear := start blank
def top (t : ℕ) (p : Mem ℕ) (i : ℕ) := p i / t
def gap (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) (i : ℕ) := t*w i - p i

/-- If a local edge is still waiting on the destination, it is
the unique outgoing arc in the current forest. -/
def wait (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (p : Mem ℕ) (i : ℕ) : ℕ :=
  let j := e i (top t p i)
  if p i < t*w i ∧ p j < t*w j then j else i

def Free (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (p : Mem ℕ) (i : ℕ) :=
  wait w e t p i = i

inductive Path (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ) (t : ℕ) (p : Mem ℕ) :
    ℕ → ℕ → Prop
  | refl {i : ℕ} (h : i ∈ S) : Path S w e t p i i
  | edge {i : ℕ} (h : i ∈ S) (g : ¬Free w e t p i) : Path S w e t p i (wait w e t p i)
  | trans {i j k : ℕ} (a : Path S w e t p i j) (b : Path S w e t p j k) : Path S w e t p i k

theorem top_lt (y : p i < t*w i) : top t p i < w i := by
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at y)
  exact (Nat.div_lt_iff_lt_mul ht).mpr (by rwa [mul_comm])

theorem top_le (ht : 0 < t) (y : p i ≤ t*w i) : top t p i ≤ w i :=
  Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans y) ht

theorem DAG.blocked (D : DAG S H w e) (v : i ∈ S) (z : ¬Free w e t p i) :
    let j := wait w e t p i
    j = e i (top t p i) ∧ p i < t*w i ∧ p j < t*w j ∧
    j ∈ S ∧ j < i ∧ (i ∈ H ∨ j ∈ H) := by
  unfold Free wait at *
  dsimp only at *
  split
  next y => rw [if_pos y] at z; exact ⟨rfl,y.1,y.2,D.step _ v _ (top_lt y.1) z⟩
  next y => rw [if_neg y] at z; exact False.elim (z rfl)

theorem Path.next (v : i ∈ S) : Path S w e t p i (wait w e t p i) := by
  by_cases z : Free w e t p i
  · rw [show wait w e t p i = i from z]; exact .refl v
  exact .edge v z

theorem Path.short (D : DAG S H w e) (z : Path S w e t p i j) :
    j ∈ S ∧ j ≤ i ∧ (i = j ∨ p j < t*w j) := by
  induction z with
  | refl v => exact ⟨v,le_rfl,.inl rfl⟩
  | edge v h =>
    obtain ⟨_,_,l,g,a,_⟩ := D.blocked v h
    exact ⟨g,a.le,.inr l⟩
  | trans _ _ f g =>
    exact ⟨g.1,g.2.1.trans f.2.1,g.2.2.elim (fun e => e ▸ f.2.2) Or.inr⟩

def Limit (S : Finset ℕ) (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) :=
  ∀ i ∈ S, p i ≤ t * w i


end NR15.Sponsor
