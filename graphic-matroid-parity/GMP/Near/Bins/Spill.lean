import GMP.Near.Bins.Marked

/-!
# Filling a spill interval

The second field of a reference is the index to mark. For a direct
bin or an unused slot this is an extra dummy cell. Duplicate marks
have the same effect as one.
-/

namespace GMP.Near.Bins

open GMP.Reduction.ArrayCode

abbrev Ref := ℕ × ℕ

def unused (z : Depot) : Ref := (0,length z)
def block (z : Depot) (k : ℕ) : Ref := (k+1,length z)
def solo (z : Depot) (i : ℕ) : Ref := (singleton z i,i)

def spill (x : Epoch) (a : Array ℕ) (u j b : ℕ) : Ref :=
  let v := load a (tag x u j)
  if v = 0 then unused x.1 else
    let k := v-1
    let r := lower (file x.1) x.1.1.2 u k+b
    if r < upper (file x.1) x.1.1.2 u k then
      let t := (cut x.2 u j).1
      let i := pickOriginal (x.1.1,t,r)
      solo x.1 i
    else unused x.1

def Spilled (x : Epoch) (u : ℕ) (v : Ref) :=
  v = unused x.1 ∨ ∃ i, Marked x i ∧ owner (file x.1) i = u ∧ v = solo x.1 i

variable {x : Epoch} {a : Array ℕ} {u i j b k : ℕ}

theorem spill_at (hit : load a (tag x u j) = k+1)
    (hi : lower (file x.1) x.1.1.2 u k+b < upper (file x.1) x.1.1.2 u k) :
    spill x a u j b = solo x.1
      (original x.1.1.2 (cut x.2 u j).1 (lower (file x.1) x.1.1.2 u k+b)) := by
  simp only [spill,hit,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ite_eq_left hi,pick_eq]

theorem Planned.spill (p : Planned x a) (h : Correct x) (hu : u < heads x)
    (hj : j < x.2.size) (b : ℕ) : Spilled x u (Bins.spill x a u j b) := by
  have r := p u hu j hj
  cases eq : load a (tag x u j) with
  | zero =>
    exact .inl (by simp only [Bins.spill,eq,ite_true])
  | succ k =>
    have lt : k < parts (file x.1) := eq.ge.trans r.1
    have hit := (r.2 k lt).mp eq
    by_cases inPart : lower (file x.1) x.1.1.2 u k+b < upper (file x.1) x.1.1.2 u k
    · obtain ⟨m,own⟩ := h.marked hu hj hit ⟨Nat.le_add_right _ _,inPart⟩
      exact .inr ⟨_,m,own,spill_at eq inPart⟩
    exact .inl (by simp only [Bins.spill,eq,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,ite_eq_right inPart])

theorem Planned.issued (p : Planned x a) (h : Correct x) (m : Marked x i) :
    let u := owner (file x.1) i
    ∃ j < x.2.size, ∃ b < gap x u, Bins.spill x a u j b = solo x.1 i := by
  obtain ⟨lt,j,hj,hit⟩ := m
  let u := owner (file x.1) i
  let t := (cut x.2 u j).1
  let k := part (file x.1) x.1.1.2 t i
  let r := positionOf x.1.1.2 t i
  let l := lower (file x.1) x.1.1.2 u k
  have hu := h.1.good.fit _ lt
  have ht := h.2 u j hj
  have small := h.1.ready.part_lt h.1.good ht lt
  have eq : load a (tag x u j) = k+1 := ((p _ hu j hj).2 _ small).mpr hit
  have pos : InChunk (file x.1) x.1.1.2 u k r := h.1.ready.chunk ht lt
  have back : lower (file x.1) x.1.1.2 u k + (r-l) = r := Nat.add_sub_of_le pos.1
  refine ⟨j,hj,r-l,pos.width_lt.trans_le (h.gap_ge hu),?_⟩
  rw [spill_at eq (by rw [back]; exact pos.2),back]
  exact congrArg (solo x.1) (h.1.ready.read ht lt)

end GMP.Near.Bins
