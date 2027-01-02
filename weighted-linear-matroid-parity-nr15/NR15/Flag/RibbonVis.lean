import NR15.Flag.RibbonLaw

/-! A whole pale run has a single pivot price interval. When
it contains a marked pair the traversal charge suffices, otherwise
one of the two free prices has advanced to its final value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}

variable {x : Ribbon.Input F}
    (g : Set.InjOn (name x.1.1) (range (Bundle.count x.1.1)))
    (below : ∀ i < Bundle.count x.1.1, name x.1.1 i < n)
    (prev : x.1.1 = Fringe.old d) (lim : n ≤ Fringe.base d)
    (post : Set.InjOn (name (Fringe.finish d)) (range (Bundle.count (Fringe.finish d))))


variable {p q : Marks.Spot} {shift : ℤ}
include g

theorem visible (h : located x.1.1 x.1.2 i j)
    (early : p.earlier → q.earlier)
    (first : p.arm = Bundle.price x.1.1 j + shift)
    (end₀ : p.arm = q.arm)
    (prev₀ : n = 0 → p.pivot = x.2.2.2.1 + shift)
    (post₀ : n = 0 → q.pivot = x.2.2.2.2 + shift)
    (above : n = 0 → p.pivot < q.pivot)
    (cost : n = 0 → p.cost = q.cost) :
    Lane.Visible (info x) (keys (view x.1) i) p q n := by
  have none {a : ℕ} : ¬Lane.orderHit (info x) a (keys (view x.1) i) :=
    fun y => Nat.not_lt_zero _ y.2.1
  have free {a : ℕ} : ¬Lane.priceHit (info x) a (keys (view x.1) i) :=
    fun y => Nat.not_lt_zero _ y.1
  have idle {z : Prop} (m : z → Lane.rangeHit (info x) (keys (view x.1) i)) :
      Marks.paid p q n z := by
    refine ⟨end₀,p.pivot,⟨fun t => ⟨above t,Or.inl ⟨rfl,(cost t).symm⟩⟩,?_⟩⟩
    intro t r
    have y := m r
    rw [(reads (P:=x.1) (F:=F) g h).1] at y
    change x.2.2.2.1 ≤ Roster.rate (board (F:=F) (view x.1)) j ∧
      Roster.rate (board (F:=F) (view x.1)) j ≤ x.2.2.2.2 at y
    rw [fee (P:=x.1) g h] at y
    left
    rw [first,prev₀ t,post₀ t]
    omega
  exact ⟨fun _ _ _ f => ⟨early,fun a => (none (f a)).elim,fun a => (none (f a)).elim⟩,
    fun _ _ f => idle (fun a => (free (f a)).elim),fun _ => idle⟩

end NR15.Flag.Ribbon

