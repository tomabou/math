import NR15.Tier.XaWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}

/-- A path from frame k to the top of pile i is also present from
frame l in pile j. -/
def depthOf (z : Cabinet F) (i : Fin n) := (piles n z i).2.1

def pinOf (z : Cabinet F) (i : Fin n) := z.1.1.1.1.2.1 i.val

structure Aligned (z : Cabinet F) (i j : Fin n) (k l : ℕ) : Prop where
  valid : k ≤ depthOf z i
  delta : depthOf z i + l = depthOf z j + k
  agree : ∀ t, k+t ≤ depthOf z i → pointed z i.val (k+t) = pointed z j.val (l+t)

theorem pointer_top {u : ℕ} (d : u = depthOf z i) :
    pointed z i.val u = pinOf z i := by
  subst u
  simp only [pointed,savedName,pinOf,depthOf,piles,ite_true]

theorem Aligned.same (p : Aligned z i j k l) : pinOf z i = pinOf z j := by
  have := p.valid;have := p.delta
  have a := p.agree (depthOf z i-k) (by omega)
  rwa [pointer_top (show k + (depthOf z i - k) = depthOf z i by omega),
    pointer_top (show l + (depthOf z i - k) = depthOf z j by omega)] at a

structure Shifted (z z' : Cabinet F) (i j : Fin n) : Prop where
  sizes : depthOf z i + depthOf z' j = depthOf z j + depthOf z' i
  prev : depthOf z' i < depthOf z i → pinOf z i = pinOf z j
  after : depthOf z i < depthOf z' i → pinOf z' i = pinOf z' j

structure Flow (z z' : Cabinet F) (n : ℕ) : Prop where
  bound : ∀ i : Fin n, depthOf z' i ≤ depthOf z i + 1
  base : ∀ (i : Fin n) k, k ≤ depthOf z i → k ≤ depthOf z' i →
    pointed z i.val k = pointed z' i.val k
  both : ∀ i j : Fin n, pinOf z i = pinOf z j ∨ pinOf z' i = pinOf z' j → Shifted z z' i j

theorem Flow.forward (s : Flow z z' n) (p : Aligned z i j k l) (r : k ≤ depthOf z' i) :
    Aligned z' i j k l := by
  have a := s.both i j (.inl p.same)
  have := p.delta;have := a.sizes
  refine ⟨r,by omega,?_⟩
  intro t v
  by_cases h : k+t ≤ depthOf z i
  · rw [← s.base i _ h v,← s.base j _ (by omega) (by omega)]
    exact p.agree t h
  have := s.bound i
  rw [pointer_top (show k+t = depthOf z' i by omega),
    pointer_top (show l+t = depthOf z' j by omega)]
  exact a.after (by omega)

end NR15.Watch
