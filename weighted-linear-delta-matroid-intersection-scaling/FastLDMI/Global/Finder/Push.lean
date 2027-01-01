import FastLDMI.Global.Finder.Classes

/-! # One selected column per active child and the common hub rows -/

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


def raw (s : Shelf h K) : Arms.Panel h g K :=
  ⟨fun x => (s.item (g x)).vector ⟨x,rfl⟩⟩

theorem push (s : Shelf h K) : s.raw.pair = s.rows.submatrix (Star.pointer s.slots.hub) id := by
  ext x j
  rcases x with x|x
  · change loneV _ _ (Star.unitVec K _) j = s.rows (h (g x)).val j
    rw [s.row,(s.valid _).unit]
  rfl

theorem agreement (e : idx (p i) = x) :
    let v : Part g i := (p i).val
    s.rows x = loneV g i ((s.flags.virtual p i).vec) := by
  rw [← e]
  exact s.row _

theorem busy (m : x ∈ s.selected p) :
    (s.flags.virtual p (g x)).vec (h (g x)) = 0 ∧
      s.raw.column x = (s.flags.virtual p (g x)).vec := by
  obtain ⟨b,n⟩ := (select_iff (i := g x) rfl).mp m
  have eq : ((p (g x)).val : Part g (g x)) = ⟨x,rfl⟩ := Subtype.ext b
  refine ⟨(s.valid _).hub _ (p (g x)).property n,?_⟩
  change _ = (s.item _).vector (p (g x)).val
  rw [eq]
  rfl

theorem idle (e : ∀ x ∈ s.selected p, g x ≠ i) :
    (s.flags.virtual p i).vec = Star.unitVec K (h i) := by
  have a : (p i).val = h i := by
    by_contra n
    exact e _ ((included p).mpr n) (group (p i))
  change (s.item i).vector (p i).val = _
  rw [a,(s.valid _).unit]

theorem ready (s : Shelf h K) (p : ∀ i, s.Label i) :
    s.raw.Ready (s.selected p) (s.flags.virtual p) :=
  ⟨fun _ m _ n e => (Port.distinct_iff.mp (allowed p).2).1 m n ((Port.hub_eq h).mpr e),
    fun _ m => busy m,fun _ m => idle m⟩

theorem close (s : Shelf h K) (B : Matrix V V K) (p : ∀ i, s.Label i) :
    accepts h (slide B) (s.flags.virtual p) ↔
      Reg (s.slots.pair (gram s.rows B)) ((s.selected p).disjSum (s.selected p)) := by
  have a := (s.ready p).conormal.close B
  rw [s.push] at a
  exact a

theorem kernel (b : Alt B) (n : f k = 1) (e : s.selected p ≠ ∅)
    (fail : ¬accepts h (slide B) (s.flags.virtual p)) :
    armsTest h k (fuse k f B) r (s.flags.virtual p) ↔
      s.slots.Success (gram s.rows B) (s.rows *ᵥ f) (s.selected p) (s.rows *ᵥ eraseHub k r) := by
  have a := (s.ready p).conormal
  have t := probe_transfer a n b (by rw [card_disjSum]; omega)
    (fun u => fail ((a.close _).mpr u)) (r := r)
  rw [s.push] at t
  exact t

theorem rest (b : Alt B) (n : f k = 1) (e : s.selected p = ∅) :
    armsTest h k (fuse k f B) r (s.flags.virtual p) ↔ r k ≠ 0 := by
  have a := (s.ready p).conormal
  rw [e] at a
  exact probe_empty a n b

end Shelf

end
end FastLDMI.Global.Finder
