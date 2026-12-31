import Rank2.RightBasis.Ready

/-! Padding with zero factors gives the compressed solver a single
fixed dimension, even when the number of independent rows depends on the data. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil
variable {n p m d : ℕ} {K : Type} [Field K] {a : Data n p m K} {u : Book m}

def padPart {Y : Type} [Zero Y] (u : Book m) (x : Fin m → Y) (j : Fin d) : Y :=
  if hj : j.val < u.count then x (u.pick ⟨j.val,hj⟩) else 0

def pad (a : Data n p m K) (u : Book m) (d : ℕ) : Data n p d K :=
  (a.1,padPart u a.2.1,padPart u a.2.2)

theorem pad_at (a : Data n p m K) (hu : u.count ≤ d) (j : Fin u.count) :
    col (pad a u d) (Fin.castLE hu j) = col (thin a u.pick) j := by
  funext z
  simp [col,entry,pad,padPart,thin,j.isLt]

theorem pad_off (a : Data n p m K) (u : Book m) (j : Fin d) (hj : u.count ≤ j.val) :
    col (pad a u d) j = 0 := by
  funext z
  simp [col,entry,pad,padPart,not_lt.mpr hj]

theorem pad_rank (a : Data n p m K) (hu : u.count ≤ d) (t : Support d) :
    rank (pad a u d) t = rank (thin a u.pick) (t ∘ Fin.castLE hu) := by
  refine rank_eq rfl (le_antisymm (space_le ?_) (space_le ?_))
  · intro i hi
    by_cases h : i.val < u.count
    · have he := pad_at a hu ⟨i.val,h⟩
      change col _ i = _ at he
      rw [he]
      exact col_mem hi
    · rw [pad_off a u i (le_of_not_gt h)]
      exact Submodule.zero_mem _
  · intro j hj
    rw [← pad_at a hu j]
    exact col_mem hj

theorem pad_full (a : Data n p m K) (hu : u.count ≤ d) :
    rank (pad a u d) (Support.all d) = rank (thin a u.pick) (Support.all u.count) :=
  pad_rank a hu _

theorem pad_first {t : Support d} (hu : u.count ≤ d) (ht : First (pad a u d) t) :
    First (thin a u.pick) (t ∘ Fin.castLE hu) := by
  refine ⟨(pad_rank a hu t).symm.trans (ht.1.trans (pad_full a hu)),fun i hi => ?_⟩
  have h := (ht.2 (Fin.castLE hu i) hi).trans_eq (pad_full a hu)
  rw [pad_rank a hu] at h
  exact h

theorem Ready.original (h : Ready a u 0) (hu : u.count ≤ d) :
    Pencil.rank (pad a u d) (Support.all d) = Pencil.rank a (Support.all m) :=
  (pad_full a hu).trans h.spans.full.symm

theorem Ready.first {s : Support m} {t : Support d} (h : Ready a u 0) (hu : u.count ≤ d)
    (hl : Lift u.pick (t ∘ Fin.castLE hu) s) (ht : First (pad a u d) t) :
    First a s :=
  h.spans.restore h.order hl (pad_first hu ht)

end Rank2.RightBasis
