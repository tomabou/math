import FastLDMI.TS2.Write.Complete
import FastLDMI.TS2.Local.Run

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

def old (z : State a K) (d : Fin n → Fin a) := z.grade.submatrix d d

def slot (z : State a K) (d : Fin n → Fin a) (i j : Fin n) := z.pick (d i) (d j)

structure Sound (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n) (π : Fin n → Fin l)
    (Z : Patch (Fin n) K l) (s : Slots (Fin n)) (h k : Fin n)
    (w : Fin n → ℕ) (B : Clock.Surface n K) (f : Clock.Row n K) : Prop where
  total : s.Total B f
  ready : Z.Ready s h k w B f t
  inv : Function.LeftInverse π t
  index : Function.Injective d
  block : ∀ i j, s.hub i ≠ s.hub j → slot z d i j = false
  edge : ∀ i ∈ Rim s h, ∀ j ∉ Rim s h, old z d i j = 0

def age (Z : Patch (Fin n) K l) (k i : Fin n) := if i = k then 0 else Z.priority i

def member (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (k i j : Fin n) :=
  i ≠ k ∧ ∃ r ∈ Z.support t i, slot z d r j = true

open scoped Classical in
def desired (z : State a K) (d : Fin n → Fin a) (t : Fin l → Fin n)
    (Z : Patch (Fin n) K l) (k i j : Fin n) : Write.Value K :=
  (extendRows k (old z d) (Z.result t k) i j, decide (member z d t Z k i j))

namespace Sound
variable (v : Sound z d t π Z s h k w B f)
include v

theorem width : l ≤ n ∧ n ≤ a := by
  constructor
  · simpa using Fintype.card_le_of_injective t v.ready.inj
  simpa using Fintype.card_le_of_injective d v.index

theorem core : i ∈ Z.active ↔ ∃ r, t r = i := by rw [←v.ready.core];simp

theorem label (i : Fin n) : t (π (s.hub i)) = s.hub i := by
  have h : s.hub i ∈ Rim s h := by
    rw [mem_rim]
    by_cases e : s.hub i = h
    · exact Or.inr e
    exact Or.inl (by rw [v.total.fixed];exact e)
  obtain ⟨r,y⟩ := v.core.mp (v.ready.rim h)
  rw [←y,v.inv]

end Sound

end Cross

end
end FastLDMI.TS2
