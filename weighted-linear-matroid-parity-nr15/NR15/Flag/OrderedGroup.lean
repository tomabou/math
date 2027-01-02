import NR15.Flag.OrderedBand

/-! A reset block is charged to its complete closed interval in the
order of the inherited arms. Zero multipliers inside the interval
are included. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}

namespace Braid
variable (c : Braid w tip ord pos)
    {K : Matrix I I F} {h : I → I} {f : I → F}
    (term : ∀ i < c.n, Finishes K h f w (tip (c.item i)))
    {price : J → ℤ}
    (uniform : ∀ i < c.n, price (c.item i) = price (c.item (c.offset i)))
    {α β : ℤ} {L : ℕ} {a : J}

def last (j : ℕ) :=
  if j+1 < c.stack.1 then c.stack.2 (j+1)-1 else c.n-1

def within (j : ℕ) (a : J) :=
  ord (c.route.entry j) ≤ ord a ∧ ord a ≤ ord (c.item (c.last j))

def depth (j : ℕ) := min (j-1) (c.stack.1-(j+2))

theorem ends (u : j < c.stack.1) : c.last j < c.n ∧ c.offset (c.last j) = c.stack.2 j := by
  unfold last
  split
  next v =>
    exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (c.entries.bounds _ v),(c.entries.links _ v).2⟩
  next v =>
    have z := c.entries.bounds j u
    have p : c.n ≠ 0 := by omega
    have t : j = c.stack.1-1 := by omega
    have e : c.stack = Ratio.sample c.jump (c.n-1) := ite_eq_right p
    exact ⟨by omega,by rw [t,e]; exact (Ratio.sampled _ _).last.symm⟩

theorem across (u : j < c.stack.1) : c.stack.2 j ≤ c.last j :=
  (c.ends u).2.symm.trans_le (Ratio.le _ _)

theorem slot (m : i < c.n) (u : j < c.stack.1) (t : c.offset i = c.stack.2 j) :
    c.within j (c.item i) := by
  have lower : c.stack.2 j ≤ i := t.symm.trans_le (Ratio.le _ _)
  have upper : i ≤ c.last j := by
    unfold last
    split
    next v => have k := c.entries.next v t; omega
    omega
  constructor
  · rcases lower.eq_or_lt with e|e
    · exact (congrArg (ord ∘ c.item) e).le
    exact (c.ordered _ _ e m).le
  rcases upper.eq_or_lt with e|e
  · exact (congrArg (ord ∘ c.item) e).le
  exact (c.ordered _ _ e (c.ends u).1).le

theorem covered (m : i < c.n) :
    ∃ j < c.stack.1, c.within j (c.item i) ∧ c.offset i = c.stack.2 j := by
  obtain ⟨j,v,h⟩ := Ratio.exists_slot c.jump m
  exact ⟨j,v,c.slot m v h,h⟩

include uniform in
theorem prices (u : j < c.stack.1) :
    price (c.item (c.last j)) = price (c.route.entry j) := by
  obtain ⟨m,e⟩ := c.ends u
  rw [uniform _ m,e]
  rfl

end Braid
end NR15.Flag.Ordered.TF
