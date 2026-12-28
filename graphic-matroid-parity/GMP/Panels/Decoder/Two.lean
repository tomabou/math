import GMP.Panels.Decoder.FirstTwo
import GMP.Panels.Decoder.Entrance

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}


namespace Odd

variable {key : Fin p → ℕ} {u v : ℕ}

theorem representative (value : ∀ z, parity key (num z) = h.lifted i Q z)
    (fit : ∀ j, key j < Tree.capacity n m) (pos : u ≠ 0) (nz : parity key u ≠ 0) :
    ∃ z ∈ h.names i Q, num z = u := by
  obtain ⟨j,rfl⟩ := touched nz
  have eq := num_decode (Nat.pos_of_ne_zero pos) (fit j)
  exact ⟨_,h.mem_names.mpr (by rw [← value,eq]; exact nz),eq⟩

private theorem triple {α : Type} [DecidableEq α] {s : Finset α} {x y z : α}
    (small : s.card ≤ 2) (a : x ∈ s) (b : y ∈ s) (c : z ∈ s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : False := by
  have sub : ({x,y,z} : Finset α) ⊆ s := by
    intro i m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption
  have cnt := (card_le_card sub).trans small
  simp [xy,xz,yz] at cnt

theorem captured (value : ∀ z, parity key (num z) = h.lifted i Q z)
    (fit : ∀ j, key j < Tree.capacity n m) (small : (h.names i Q).card ≤ 2)
    (a : Ready (parity key) 0 u) (b : Ready (parity key) u v)
    (hit : parity key (num x) ≠ 0) : u = num x ∨ v = num x := by
  by_contra no
  push Not at no
  have nz := (positive x).ne'
  have first := (a.first _ nz nz hit).1
  have second := (b.first _ nz (Ne.symm no.1) hit).1
  have distinct := (b.sound second).1
  obtain ⟨y,hy,ey⟩ := representative value fit first (by rw [(a.sound first).2]; exact one_ne_zero)
  obtain ⟨z,hz,ez⟩ := representative value fit second (by rw [(b.sound second).2]; exact one_ne_zero)
  have hx : x ∈ h.names i Q := h.mem_names.mpr (by rwa [← value])
  exact triple small hz hy hx
    (fun e => distinct (ez.symm.trans ((congrArg num e).trans ey)))
    (fun e => no.2 (ez.symm.trans (congrArg num e)))
    (fun e => no.1 (ey.symm.trans (congrArg num e)))

theorem top_value (value : ∀ z, parity key (num z) = h.lifted i Q z)
    (fit : ∀ j, key j < Tree.capacity n m) (small : (h.names i Q).card ≤ 2)
    {q : ℕ × ℕ} (out : TopTwo key q) (x : Node n m) :
    Trail.unitOf q.1 x + Trail.unitOf q.2 x = h.lifted i Q x := by
  obtain ⟨a,b⟩ := out
  rw [← value]
  have nz := (positive x).ne'
  by_cases e : q.2 = num x
  · have good := b.sound (by omega)
    simp only [Trail.unitOf,e,ite_true]
    rw [ite_eq_right (Ne.symm (e ▸ good.1)),zero_add,← e,good.2]
  rw [Trail.unitOf,Trail.unitOf,ite_eq_right e,add_zero]
  by_cases l : q.1 = num x
  · have good := a.sound (by omega)
    rw [ite_eq_left l,← l,good.2]
  rw [ite_eq_right l]
  exact (of_not_not fun hit => (captured value fit small a b hit).elim l e).symm

end Odd

end GMP.Panels.Decoder
