import GMP.Near.Tiny.Register

/-!
# A common potential for every numerical query and every copy

The local states do not depend on a copy. Rebuilding a numerical
directory therefore requires no replenishment of this potential.
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Reduction.ArrayCode Finset

variable {E : Type} {S T : Bins.Snapshot E} {d : Shape} {L : Short.Library}
    {w : Words} {u s C F t : ℕ} {y : Bins.Feed} {z : Bins.Depot}

def point (d : Shape) (L : Short.Library) (u : ℕ) : Site := ⟨d,L,u⟩

structure Valid (d : Shape) (L : Short.Library) (S : Bins.Snapshot E) (w : Words) : Prop where
  size : w.size = L.1.size
  hold : ∀ u < L.1.size, (point d L u).Local S (load w u)

def due (d : Shape) (L : Short.Library) (w : Words) (u : ℕ) :=
  (point d L u).debt (load w u)

def bank (d : Shape) (L : Short.Library) (C : ℕ) (w : Words) :=
  C*∑ u ∈ Finset.range L.1.size, due d L w u

theorem bank_le (h : Short.Charted y z L d.1) (C : ℕ) (w : Words) :
    bank d L C w ≤ C*(2*Bins.length z) := by
  have pre (i : ℕ) (le : i ≤ L.1.size) :
      ∑ u ∈ Finset.range i, due d L w u ≤ 2*Bins.first z.1.2 i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have a := ih (Nat.le_of_succ_le le)
      have b := h.span i le
      have c : Bins.first z.1.2 i ≤ Bins.first z.1.2 (i+1) := h.stock.ready.le (le.trans_eq h.size)
      have g : due d L w i ≤ 2*Short.extent L i := Site.debt_le _ _
      omega
  have b := pre _ le_rfl
  have top : Bins.first z.1.2 (Bins.owners (Bins.file z)) = Bins.length z := h.stock.ready.top
  rw [h.size,top] at b
  rw [bank,h.size]
  exact Nat.mul_le_mul_left _ b

theorem Started.valid (h : Started d L w) (S : Bins.Snapshot E)
    (c : Short.Charted y z L d.1) : Valid d L S w := by
  refine ⟨h.size,?_⟩
  intro u hu
  obtain ⟨a,e,v⟩ := h.cell u hu
  rw [load,e,Option.getD_some]
  exact Site.Local.start S (c.bound (hu.trans_eq c.size)) v

theorem Valid.later (h : Valid d L S w) (c : Bins.Changes S T) : Valid d L T w :=
  ⟨h.size,fun i hi => (h.hold i hi).later c⟩

theorem Valid.store (h : Valid d L S w) (hu : u < L.1.size)
    (valid : (point d L u).Local S s) : Valid d L S (Cost.write w u s).1 := by
  refine ⟨Array.size_setIfInBounds.trans h.size,?_⟩
  intro i hi
  simp only [Cost.write]
  rw [load_write _ _ _ _ (hu.trans_eq h.size.symm)]
  split
  next eq => exact eq ▸ valid
  exact h.hold i hi

end GMP.Near.Tiny
