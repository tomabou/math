import GMP.Hues.Cursors
import GMP.Hues.Reference

/-!
# Membership of the selected list

The hash-free class test uses the same label map at construction and
query time, with zero reserved for the missing class. Deletions can
suppress a row but cannot change its class.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Queries GMP.Near GMP.Near.Prefix GMP.Reduction.ArrayCode

variable {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data}
  {d : Directory} {g : Array ℕ} {x : Roster}

def selected (a : Data) (u : Front (Fin N)) (y : Header) (ban : Classes.Ban) (i : ℕ) :=
  ∃ j : Fin N, j.val = i ∧ Posts.Permitted u ban j ∧ headAt (a,i) = y

theorem Live.range (h : Live a u x g d) (y : Header) :
    x.1.value (address y) < d.size := by
  rw [h.layout.spans.size]
  exact h.layout.index.bound _

theorem Live.matches (h : Live a u x g d) (z : Hues.State) (y : Header) (i : ℕ) :
    (lists u z x.2.1 d).member (x.1.value (address y)) i ↔
      active u i ∧ headAt (a,i) = y := by
  let j := x.1.value (address y)
  have small : j < a.size+1 := h.layout.index.bound _
  change (field u z x.2.1).Inside (span d j) i ↔ _
  rw [h.layout.spans.cell j small]
  change (∃ k, load g j ≤ k ∧ k < load g (j+1) ∧ i = load x.2.1 k ∧ active u i) ↔ _
  constructor
  · rintro ⟨k,lo,hi,rfl,on⟩
    obtain ⟨lt,same⟩ := h.layout.sorted.entry small lo hi
    exact ⟨on,(h.layout.index.test lt y).mp same⟩
  · rintro ⟨on,matchRow⟩
    have hi : i < a.size := by
      obtain ⟨q,rfl,_⟩ := on
      rw [h.size]
      exact q.isLt
    obtain ⟨lo,high⟩ := h.layout.sorted.inside hi
    have eq := (h.layout.index.test hi y).mpr matchRow
    rw [eq] at lo high
    exact ⟨_,lo,high,(h.layout.sorted.perm.get_pos hi).symm,on⟩

theorem Live.excludes (h : Live a u x g d) (ok : Hues.Valid u z)
    (y : Header) (ban : Classes.Ban) :
    Excluding (lists u z x.2.1 d) (key u) (x.1.value (address y))
      (reference (z,ban)).1 = selected a u y ban := by
  funext i
  apply propext
  rw [Excluding,h.matches]
  have ref := (ok.reference ban).2.1
  constructor
  · rintro ⟨⟨on,eq⟩,off⟩
    obtain ⟨q,rfl,live⟩ := on
    exact ⟨q,rfl,(ref q).mp ⟨⟨q,rfl,live⟩,off⟩,eq⟩
  · rintro ⟨q,rfl,live,eq⟩
    obtain ⟨on,off⟩ := (ref q).mpr live
    exact ⟨⟨on,eq⟩,off⟩

end GMP.Hues.Private
