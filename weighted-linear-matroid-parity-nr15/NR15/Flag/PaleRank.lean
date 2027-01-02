import NR15.Flag.PalePart

/-! Comparing two nonzero terms reduces to comparing the new
pair, then the old arm inside a fixed pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F N H : Type} [Field F] [DecidableEq N] [Fintype N]
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} {L : (N → F) →ₗ[F] (N → F)}
  {j : N} {h x y z u v : N → F} {s : N → ℤ}

variable [DecidableEq H] [Fintype H]
    {T : Set H} [Fintype ↥T] {U : ↥T → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {seed : ∀ i,U i} {m : ↥T} {r : ∀ i,U i → ℕ}
    {stem : H → N} {w : ∀ i,U i → N → F}
    {π : ↥T → ℕ}

def post (m : ↥T) {seed : ∀ i,U i} : Option (Side seed m) → ↥T
  | none => m
  | some q => zoneOf q

theorem away {i : ↥T} (q : Option (Side seed m)) (a : U m)
    (t : i ≠ m) (h : i ≠ post m q) : index seed m q a i = seed i := by
  cases q with
  | none => exact twin_zero a i t
  | some q => exact twin_away q a t h

theorem aligned {i : ↥T} (q : Option (Side seed m)) (a b : U m) (t : i ≠ m) :
    index seed m q a i = index seed m q b i := by
  cases q with
  | none => rw [twin_zero _ _ t,twin_zero _ _ t]
  | some q =>
    by_cases g : i = zoneOf q
    · subst i; rw [twin_at,twin_at]
    rw [twin_away _ _ t g,twin_away _ _ t g]

variable (unique : Function.Injective (zoneOf (seed:=seed) (m:=m)))
    (inj : Function.Injective π)
    (low : ∀ i, π m ≤ π i)
    (zero : ∀ i a, a ≠ seed i → r i (seed i) < r i a)
include unique inj in
theorem distinct : Function.Injective (π ∘ (post (seed:=seed) m)) := by
  apply inj.comp
  rintro (_|i) (_|j) g
  · rfl
  · exact (other j g.symm).elim
  · exact (other i g).elim
  exact congrArg some (unique g)

include unique inj low zero
theorem better {q t : Option (Side seed m)} {a b : U m}
    (e : Wins π r (index seed m q a) (index seed m t b)) :
    π (post m q) < π (post m t) ∨ q = t ∧ r m a < r m b := by
  obtain ⟨i,g,h⟩ := e
  rcases lt_trichotomy (π (post m q)) (π (post m t)) with w|w|w
  · exact Or.inl w
  · have eq : q = t := distinct unique inj w
    subst t
    have p : i = m := by_contradiction fun u => g.ne
      (congrArg (r i) (aligned q a b u))
    subst i
    exact Or.inr ⟨rfl,by simpa only [index,merge_main] using g⟩
  have l : π i ≤ π (post m t) := by
    by_contra! u
    rw [away t b (fun z => u.not_ge ((congrArg π z).le.trans (low _)))
      (fun k => u.ne (congrArg _ k.symm))] at g
    by_cases k : index seed m q a i = seed i
    · rw [k] at g;exact g.false
    exact g.not_ge (zero _ _ k).le
  cases q with
  | none => exact (w.not_ge (low _)).elim
  | some q =>
    have mq : index seed m t b (zoneOf q) = seed (zoneOf q) :=
      away t b (other q) (fun p => w.ne (congrArg _ p.symm))
    have o := h (zoneOf q) (l.trans_lt w)
    rw [twin_at,mq] at o
    exact (o.elim (fun p => q.val.2.prop p.symm) (fun p => p.not_ge (zero _ _ q.val.2.prop).le)).elim
end NR15.Flag.Ordered.Pale
