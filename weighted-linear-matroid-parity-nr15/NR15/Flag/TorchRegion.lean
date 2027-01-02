import NR15.Flag.TorchGauge
import NR15.Tier.FoldParent
import NR15.Tier.FoldClockCost
/-! Trial domains are laminar. A single time order suffices to
propagate every trial row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}

def region (p : Level.Sound N x) (q : Slot x) (c : Bool) :=
  if c then Body p q else Fold.Core p q
def atDepth (q : Slot x) (c : Bool) := if c then top q else bot q

theorem subset (p : Level.Sound N x) (a : Slot x) (b : Bool) :
    region p a b ⊆ Body p a := by
  cases b
  · exact Fold.shrink p a
  exact Finset.Subset.refl _

theorem from_core (p : Level.Sound N x) (a : Slot x) (b : Bool) :
    Fold.Core p a ⊆ region p a b := by
  cases b
  · exact Finset.Subset.refl _
  exact Fold.shrink p a

def Above (p : Level.Sound N x) (q r : Slot x) :=
  top q ≤ top r ∧ Body p r ⊆ Body p q

namespace Above
theorem refl (p : Level.Sound N x) (q : Slot x) : Above p q q :=
  ⟨le_rfl,Finset.Subset.refl _⟩

theorem at_axis (v : i₀ ∈ Body p₀ q) (u : i₀ ∈ Body p₀ q₀) (h : top q ≤ top q₀) :
    Above p₀ q q₀ := by
  rcases lt_or_eq_of_le h with h|h
  · exact ⟨h.le,(Fold.core_hit v u h).2.trans (Fold.shrink _ _)⟩
  rw [Fold.same_slot v u h.le (h.ge.trans (Fold.depth p₀ q))]
  exact refl _ _

theorem child (h : Fold.Child p₀ q q₀) : Above p₀ q q₀ :=
  ⟨(Fold.depth p₀ q).trans (by rw [h.1];omega),h.sub⟩

theorem trans (v : Above p₀ q q₀) (u : Above p₀ q₀ q₁) :
    Above p₀ q q₁ := ⟨v.1.trans u.1,u.2.trans v.2⟩

theorem trim (v : Above p₀ q q₀) (u : q ≠ q₀) :
    bot q < top q₀ ∧ Body p₀ q₀ ⊆ Fold.Core p₀ q := by
  have h := Fold.home p₀ q₀
  exact Fold.core_hit (v.2 h) h (lt_of_le_of_ne v.1 fun d =>
    u (Fold.same_slot (v.2 h) h d.le (d.ge.trans (Fold.depth p₀ q))))

theorem passed (v : Above p₀ q q₀) (u : q ≠ q₀) : time q < time q₀ :=
  earlier_time (.inl ((v.trim u).1.trans_le (Fold.depth p₀ q₀)))

theorem lift (v : Above p₀ q q₀) (u : q ≠ q₀) :
    ∃ a, Above p₀ q a ∧ Fold.Child p₀ a q₀ := by
  obtain ⟨a,t⟩ := parent_of p₀ (Nat.zero_le _ |>.trans_lt (v.trim u).1)
  have h := Fold.home p₀ q₀
  refine ⟨a,at_axis (v.2 h) (t.sub h) ?_,t⟩
  by_contra! b
  have l := (Fold.core_hit (t.sub h) (v.2 h) b).1
  have d := (v.trim u).1
  have := Fold.depth p₀ q
  have := t.1
  omega

def test (w : Fold.Book F) (q r : ℕ) :=
  decide (Fold.firstAt w.2 q ≤ Fold.firstAt w.2 r) &&
    Fold.inHead w q (Fold.headAt w.2 r)

theorem test_ok (p : Level.Sound N x) (q r : Slot x) :
    test (Fold.book x) q.val r.val = true ↔ Above p q r := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq]
  change top q ≤ top r ∧ Fold.inHead (Fold.book x) q.val (hub p r).val = true ↔ _
  rw [Fold.head_iff (p:=p)]
  exact ⟨fun h => at_axis h.2 (Fold.home p r) h.1,fun h => ⟨h.1,h.2 (Fold.home p r)⟩⟩

end Above
end NR15.Flag.Aux.Torch
