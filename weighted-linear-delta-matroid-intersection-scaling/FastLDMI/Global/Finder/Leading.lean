import FastLDMI.Global.Finder.Reassemble

/-! # Lifting a virtual leading term and all higher tests -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}

variable {u : Record V K}
    (o : s.Preparatory k B f) (v : u.Correct k s.slots (gram s.rows B) (s.rows *ᵥ f))
    {w : Board k (s.combine k u)}
    {z j : ↥(s.combine k u).indices}


def outLabel (k : V) (s : Shelf h K) {u : Record V K} {x : V}
    (m : x ∈ u.indices) : ↥(s.combine k u).indices := ⟨x,mem_insert_of_mem m⟩

theorem new_at (n : j.val ≠ k) : j.val ∈ u.indices := (mem_insert.mp j.property).resolve_left n

theorem new_level (w : Board k (s.combine k u)) (n : j.val ≠ k) :
    w.flag.level j = u.height j.val := if_neg n

theorem new_read (w : Board k (s.combine k u)) (n : j.val ≠ k) :
    (w.flag.arm j).reads r ↔ s.rows *ᵥ eraseHub k r ⬝ᵥ u.vector j.val ≠ 0 := by
  change r ⬝ᵥ extendRows k s.rows u j.val ≠ 0 ↔ _
  rw [extendRows_row,if_neg n,lift_dot]

theorem blank_read (w : Board k (s.combine k u)) (e : j.val = k) :
    (w.flag.arm j).reads r ↔ r k ≠ 0 := by
  change r ⬝ᵥ extendRows k s.rows u j.val ≠ 0 ↔ _
  rw [extendRows_row,if_pos e,Star.dot_unit]

theorem lower_blank (w : Board k (s.combine k u)) (e : j.val = k) :
    w.flag.level j = 0 := if_pos e

theorem proper (w : Board k (s.combine k u)) (m : w.flag.improves j z) :
    z.val ≠ k := fun e => m.not_ge ((lower_blank w e).trans_le (Nat.zero_le _))

include v

theorem chosen (j : ↥(s.combine k u).indices) (n : j.val ≠ k) :
    s.selected (s.source k u j) = u.pick j.val := by
  rw [source,if_neg n,read_ok (v.legal _ (new_at n))]

theorem project_higher (w : Board k (s.combine k u)) (n : j.val ≠ k) :
    w.flag.higher Arms.Point.reads j r ↔ u.higher j.val (s.rows *ᵥ eraseHub k r) := by
  constructor
  · rintro ⟨z,a,b⟩
    have m := proper w a
    refine ⟨z.val,new_at m,?_,(new_read w m).mp b⟩
    rw [← new_level w n,← new_level w m]
    exact a
  rintro ⟨x,m,t,b⟩
  let z := s.outLabel k m
  have a : z.val ≠ k := away m v
  refine ⟨z,?_,(new_read w a).mpr b⟩
  unfold Flag.improves
  rw [new_level w n,new_level w a]
  exact t

theorem blank_higher (w : Board k (s.combine k u)) (m : j.val = k)
    (n : s.selected p ≠ ∅)
    (b : s.slots.Success (gram s.rows B) (s.rows *ᵥ f) (s.selected p) (s.rows *ᵥ eraseHub k r)) :
    w.flag.higher Arms.Point.reads j r := by
  obtain ⟨x,t,a⟩ := v.covers _ (allowed p) _ b
  let z := s.outLabel k t
  have h : z.val ≠ k := away t v
  refine ⟨z,?_,(new_read w h).mpr a⟩
  unfold Flag.improves
  rw [lower_blank w m,new_level w h]
  exact v.pos x t

end Shelf

end
end FastLDMI.Global.Finder
