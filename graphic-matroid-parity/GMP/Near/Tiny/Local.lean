import GMP.Near.Tiny.Price

/-!
# Local colors for lazy small-list maintenance

Positive local colors partition a superset of the live occurrences.
Every local class lies in one global color class. A global merge
or deletion therefore needs no immediate broadcast.
-/

namespace GMP.Near.Tiny

structure Site where
  d : Shape
  lib : Short.Library
  owner : ℕ

namespace Site

def length (a : Site) := Short.extent a.lib a.owner
def row (a : Site) (i : ℕ) := (Short.name a.lib a.owner i).1
def shade (a : Site) (s i : ℕ) := color a.d s i

variable {E : Type}

structure Local (a : Site) (S : Bins.Snapshot E) (s : ℕ) : Prop where
  width : a.length ≤ a.d.1
  pos : Positions a.d a.lib a.owner s
  live : ∀ i < a.length, S.active (a.row i) → 0 < a.shade s i
  same : ∀ i < a.length, ∀ j < a.length, 0 < a.shade s i →
    a.shade s i = a.shade s j → S.color (a.row i) = S.color (a.row j)

variable {S T : Bins.Snapshot E} {a : Site} {s x i j ref : ℕ}

theorem Local.start (S : Bins.Snapshot E) (width : a.length ≤ a.d.1)
    (h : Initial a.d a.lib a.owner s) : a.Local S s := by
  refine ⟨width,h.pos,?_,?_⟩
  · intro i hi _
    rw [shade,h.distinct _ hi]
    exact Nat.succ_pos _
  intro i hi j hj _ eq
  rw [shade,shade,h.distinct _ hi,h.distinct _ hj] at eq
  rw [Nat.succ.inj eq]

theorem Local.later (h : a.Local S s) (change : Bins.Changes S T) : a.Local T s :=
  ⟨h.width,h.pos,fun _ hi live => h.live _ hi (change.delete _ live),
    fun i hi j hj pos eq => change.merge _ _ (h.same i hi j hj pos eq)⟩

theorem Local.inside (h : a.Local S s) (hi : i < a.d.1) (pos : 0 < a.shade s i) :
    i < a.length := lt_of_not_ge fun ge => pos.ne' (h.pos.high _ hi ge)

def Block (a : Site) (S : Bins.Snapshot E) (ref s x : ℕ) :=
  x = 0 ∨ (0 < ref ∧ ∃ j < a.length, a.shade s j = x ∧ S.color (a.row j) = S.key ref)

theorem Block.forbidden (h : a.Local S s) (b : a.Block S ref s x)
    (hi : i < a.length) (pos : 0 < a.shade s i) (eq : a.shade s i = x) :
    0 < ref ∧ S.color (a.row i) = S.key ref := by
  rcases b with rfl|⟨pr,j,hj,cj,kj⟩
  · exact (pos.ne' eq).elim
  exact ⟨pr,(h.same i hi j hj pos (eq.trans cj.symm)).trans kj⟩

theorem Block.permits (h : a.Local S s) (b : a.Block S ref s x)
    (hi : i < a.length) (yes : Aggregate.available S ref (a.row i)) :
    a.shade s i ≠ x := by
  intro eq
  obtain ⟨pr,bad⟩ := b.forbidden h hi (h.live _ hi yes.1) eq
  exact yes.2.elim pr.ne' (fun ne => ne bad)

end Site
end GMP.Near.Tiny
