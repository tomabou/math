import NR15.Flag.WharfSpec
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

variable {I L : Type} [DecidableEq I] [DecidableEq L] 
    {n k t i j : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {u : Form F} {l m : I}

def indexMap (x : Deck.Input) := Stack.spread (Deck.index x).1 (fun _ => 0) id
def locator (x : Deck.Input) (K : ℕ) :=
  scatter x.1.1 (fun j => (Deck.row x (x.1.2 j)).1.1)
    (fun j => Zone.physical K (x.1.2 j)) (indexMap x)

variable [Fintype I] {s p : I → ℤ} {x : Deck.Input}
    (h : Deck.Source d s p v (addr u d v) x)
include h

theorem inv {i : ℕ} (w : i < x.1.1) : ∃ j, v j = x.1.2 i := by
  have r : x.1.2 i ∈ RangeCheck.support x.1 := mem_image_of_mem _ (mem_range.mpr w)
  rw [h.list.1] at r
  obtain ⟨j,_,e⟩ := mem_image.mp r
  exact ⟨j,e⟩

theorem at_hub (l : I) :
    locator x (N u.2) (addr u d v ⟨l,none⟩) = Zone.physical (N u.2) (v l) := by
  obtain ⟨j,a,e⟩ := h.list.exists (named v l)
  rw [← h.hub,← e]
  unfold locator
  refine scatter_on (i:=j) (dest:=fun k => (Deck.row x (x.1.2 k)).1.1) (f:=fun k => Zone.physical (N u.2) (x.1.2 k)) a ?_
  intro i w t
  obtain ⟨m,b⟩ := inv h w
  rw [e,← b,h.hub,h.hub] at t
  have q : l=m := congrArg Sigma.fst (h.unique t)
  rw [e,← b,q]

theorem at_arm (l : I) (j : Fin (d l).n) :
    locator x (N u.2) (addr u d v ⟨l,some j⟩) = addr u d v ⟨l,some j⟩ := by
  unfold locator
  refine (scatter_off ?_).trans ?_
  · intro i w t
    obtain ⟨m,b⟩ := inv h w
    rw [← b,h.hub] at t
    have e := h.unique t
    have q : l=m := congrArg Sigma.fst e
    subst m; cases e
  apply Stack.spread_on
  rw [h.records.1]
  exact named _ _

theorem locate (a : Deck.Cells d) :
    locator x (N u.2) (addr u d v a) = loc u d v a := by
  rcases a with ⟨l,_|j⟩
  · exact at_hub h l
  exact at_arm h l j

end NR15.Flag.Aux.Wharf
