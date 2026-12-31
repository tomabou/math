import Rank2.UniformForest.Ranks

/-! A single prefix scan converts the owner counts to base addresses.
The intervals are disjoint, include every present row and require at
most as many slots as the input vector has entries. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

namespace Slots
variable {x : Owners n m} {i j : Fin n} {r s : Fin m}
variable {z : Positions n m}

theorem place_end (hi : x.get i = some r) : place x r i < start x (r.val+1) := by
  rw [start_step]
  exact Nat.add_lt_add_left (seen_lt hi i.isLt) _

theorem place_bound (hi : x.get i = some r) : place x r i < n :=
  (place_end hi).trans_le ((start_mono x r.isLt).trans (total x))

theorem place_inj (hi : x.get i = some r) (hj : x.get j = some s)
    (he : place x r i = place x s j) : i = j := by
  rcases lt_trichotomy r.val s.val with h|h|h
  · have h₁ := (place_end hi).trans_le (start_mono x h)
    have h₂ : start x s.val ≤ place x s j := Nat.le_add_right ..
    exact ((h₁.trans_le h₂).ne he).elim
  · have hh := Fin.ext h
    subst s
    exact seen_inj hi hj (Nat.add_left_cancel he)
  have h₁ := (place_end hj).trans_le (start_mono x h)
  have h₂ : start x r.val ≤ place x r i := Nat.le_add_right ..
  exact ((h₁.trans_le h₂).ne he.symm).elim

abbrev RowBase (m : ℕ) := ℕ × Vector ℕ m

structure Starts (x : Owners n m) (u : ℕ) (z : RowBase m) : Prop where
  cursor : z.1 = start x u
  stored : ∀ r : Fin m, r.val < u → z.2.get r = start x r.val

/-- Read count, advance cursor, write old cursor to the new cell
and package the updated state. -/
def advance (z : Positions n m) (r : Fin m) (t : RowBase m) : Run (RowBase m) :=
  .step (t.1+z.size.get r,t.2.set r.val t.1 r.isLt) 16

def offsets (z : Positions n m) :=
  pass (clear m (0 : ℕ)) fun a => tick 4 (sweep (advance z) (0,a))

theorem advances (hz : Prefix x n z) (r : Fin m) (y : RowBase m)
    (hy : Starts x r.val y) :
    Post (advance z r y) 16 0 (Starts x (r.val+1)) := by
  refine ⟨⟨?_,fun s hs => ?_⟩,le_rfl,le_rfl⟩
  · simp only [advance,Run.step,hy.cursor,hz.size,start_step]
  simp only [advance,Run.step,get_write]
  split
  next h => subst s; exact hy.cursor
  exact hy.stored s (by omega)

def offsetsW (m : ℕ) := 31*m+22

theorem offsets_ok (hz : Prefix x n z) : Post (offsets z) (offsetsW m) 0 (Starts x m) := by
  let y : RowBase m := (0,(clear m 0).val)
  have h₀ : Starts x 0 y := ⟨(start_zero x).symm,fun _ h => (by omega)⟩
  have h := sweep_ok h₀ (advances hz)
  refine ⟨h.val,?_,max_le le_rfl h.peak⟩
  change 6*m+6+4+(4+(sweep (advance z) y).work) ≤ _
  have hw := h.work
  unfold sweepW at hw
  unfold offsetsW
  omega

end Slots
end Rank2.UniformForest
