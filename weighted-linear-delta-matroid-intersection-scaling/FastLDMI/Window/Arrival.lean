import FastLDMI.Window.Meter

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {n : ℕ}
  (p : R.Ready D)

variable {m k₀ : ℕ} {c : V → ℕ} {r : V → V} {a b' : Option V} {y : V} {t : K}

theorem after_zero (s : State V K) (D : Data V K) (y i : V) :
    after s D y i 0 = now s D y := by
  ext; simp [after]

namespace Ready
include p

theorem arrive (z : R.Stage s n c r) (w : k₀ ≤ n) (cut : Cut s c k₀ m)
    (e : R.Meter D s m y i t) (a' : Lead R.rank k₀ (R.past D y) a) :
    Lead s.rank m (after s D y i t) (rep r a) :=
  (p.rise z w cut).lead (e.transport p.alt) a'

theorem passive (z : R.Stage s n c r) (h : s.Valid M)
    (e : R.Meter D s s.last y i 0) (a' : Lead R.rank n (R.past D y) a) :
    s.seen y = true ∧ s.first y = rep r a := by
  have q := p.arrive z le_rfl (z.total h) e a'
  rw [after_zero] at q
  have yes := h.book.recorded q.contact.1.1 q.contact.2
  have w := h.book.exists_at yes
  refine ⟨yes,h.book.unique w q.contact.1.1 ?_⟩
  exact le_antisymm (h.book.early q.contact.1.1 q.contact.2)
    (q.early _ ⟨⟨w,h.book.bound _⟩,h.book.contact yes⟩)

end Ready

def Distant (R : Roster V K) (s : State V K) (i : V) (m : ℕ) :=
  ∀ j, Present s.rank m (some j) → ∀ l, s.vector j l ≠ 0 → R.root l ≠ R.root i

theorem Ready.contact (p : R.Ready D) (a : R.active i) (u : y ∈ R.grant i)
    (d : R.Distant s i m) (e : R.read i y * D.c i = 0) :
    R.Meter D s m y i (R.read i y) :=
  ⟨e,fun j w t z => p.factor i a y u t (d _ w _ z)⟩

theorem Stage.distant (z : R.Stage s n c r) (p : R.Ready D) (h : R.before i k₀)
    (a : Cut s c k₀ m)
    (generated : ∀ j, 0 < s.stamp j → ∀ l, s.vector j l ≠ 0 →
      ∃ t, R.active t ∧ R.stamp t ≤ c j ∧ l ∈ R.grant t) :
    R.Distant s i m := by
  intro j w l y
  obtain ⟨t,v,b,u⟩ := generated j w.1 _ y
  rw [p.locality _ v _ u]
  exact fun e => (h t v e).not_ge (b.trans ((a _ w.1).mp w.2))

end Roster

end
end FastLDMI.Gliding
