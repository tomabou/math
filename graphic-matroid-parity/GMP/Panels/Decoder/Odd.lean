import GMP.Panels.Decoder.Indexed

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


namespace Odd

variable {s a b : ℕ} {f : ℕ → Bit}

/-- The least positive key with odd current multiplicity, with
one possible key masked. Zero represents the empty answer. -/
structure Ready (f : ℕ → Bit) (s a : ℕ) : Prop where
  sound : a ≠ 0 → a ≠ s ∧ f a = 1
  first : ∀ x, x ≠ 0 → x ≠ s → f x ≠ 0 → a ≠ 0 ∧ a ≤ x

def step (s a b : ℕ) :=
  if b = 0 ∨ b = s then a else if a = 0 then b else if a = b then 0 else a

def flip (f : ℕ → Bit) (b x : ℕ) := f x + one b x

theorem same (off : b ≠ a) : flip f b a = f a := by simp [flip,one,off]
theorem hit (f : ℕ → Bit) (b : ℕ) : flip f b b = f b + 1 := by simp [flip,one]

theorem Ready.masked (old : Ready f s a) (off : b = 0 ∨ b = s) :
    Ready (flip f b) s a := by
  have away (x : ℕ) (nz : x ≠ 0) (hs : x ≠ s) : flip f b x = f x :=
    same (by omega)
  constructor
  · intro nz
    obtain ⟨hs,yes⟩ := old.sound nz
    exact ⟨hs,(away _ nz hs).trans yes⟩
  intro x nz hs live
  exact old.first x nz hs (by rwa [away x nz hs] at live)

theorem Ready.fresh (old : Ready f s 0) (nz : b ≠ 0) (ok : b ≠ s) :
    Ready (flip f b) s b := by
  have zero (x : ℕ) (n : x ≠ 0) (v : x ≠ s) : f x = 0 :=
    of_not_not fun bad => (old.first x n v bad).1 rfl
  constructor
  · exact fun _ => ⟨ok,by rw [hit,zero _ nz ok,zero_add]⟩
  intro x n v live
  by_cases eq : b=x
  · exact ⟨nz,eq.le⟩
  exact (live ((same eq).trans (zero _ n v))).elim

theorem Ready.clear (old : Ready f s a) (nz : a ≠ 0)
    (earlier : ∀ x, f x ≠ 0 → x ≤ a) : Ready (flip f a) s 0 := by
  refine ⟨by simp,?_⟩
  intro x n v live
  by_cases eq : a=x
  · subst x
    have yes := (old.sound nz).2
    exact (live (by rw [hit,yes,add_same_zero])).elim
  rw [same eq] at live
  exact (eq (le_antisymm (old.first x n v live).2 (earlier x live))).elim

theorem Ready.keep (old : Ready f s a) (nz : a ≠ 0) (diff : a ≠ b)
    (earlier : ∀ x, f x ≠ 0 → x ≤ b) : Ready (flip f b) s a := by
  obtain ⟨hs,yes⟩ := old.sound nz
  refine ⟨fun _ => ⟨hs,(same diff.symm).trans yes⟩,?_⟩
  intro x n v live
  by_cases eq : b=x
  · exact ⟨nz,eq ▸ earlier a (by rw [yes]; exact one_ne_zero)⟩
  rw [same eq] at live
  exact old.first x n v live

theorem Ready.next (old : Ready f s a) (earlier : ∀ x, f x ≠ 0 → x ≤ b) :
    Ready (flip f b) s (step s a b) := by
  unfold step
  split
  · exact old.masked (by assumption)
  next on =>
    split
    · next z => subst a; exact old.fresh (by omega) (by omega)
    next nz =>
      split
      · next eq => subst b; exact old.clear nz earlier
      next ne => exact old.keep nz ne earlier

end Odd

end GMP.Panels.Decoder

