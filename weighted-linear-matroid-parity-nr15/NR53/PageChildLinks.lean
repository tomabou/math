import NR53.PageArchive
import NR53.PackBudget

/-! A proof label per actual child suffices. The program reads the physical parent pointer, while the proof charges its visit to the corresponding proper subtree. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
open scoped Classical
variable {Z : Region} {d : H → Option Z.H}
structure FamilyLinks (S : Set H) (Z : Region) (d : H → Option Z.H) : Prop where
  live : ∀ i, (Z.S i).Nonempty
  parent : ∀ h ∈ S, ∀ y, d h = some y → Z.S y ⊂ Z.S Z.x
  separate : ∀ h ∈ S, ∀ k ∈ S, h ≠ k → ∀ y v, d h = some y → d k = some v →
    Disjoint (Z.S y) (Z.S v)

def refOf (R : Hubs D H) (S : Set H) {Z : Region} (d : H → Option Z.H)
    (i : ℕ) : Option Z.H :=
  if h : i < n then
    let x := R.ofAxis ⟨i,h⟩
    if x ∈ S ∧ i ≠ (R.hub x).val then d x else none
  else none

theorem refOf_tip {u₀ : U} (q : R.tag u₀ ∈ S) :
    refOf (Z:=Z) R S d (R.tip u₀).val = d (R.tag u₀) := by
  rw [refOf,dite_eq_left (R.tip u₀).isLt]
  exact ite_eq_left ⟨q,fun e => R.diff _ (Fin.ext e)⟩

theorem refOf_some {i : ℕ} {y : Z.H} (q : refOf (Z:=Z) R S d i = some y) :
    ∃ k : Fin n, i = k.val ∧ R.ofAxis k ∈ S ∧ k ≠ R.hub (R.ofAxis k) ∧ d (R.ofAxis k) = some y := by
  rw [refOf] at q
  split at q
  · dsimp only at q
    split at q
    next t => exact ⟨_,rfl,t.1,fun e => t.2 (congrArg Fin.val e),q⟩
    contradiction
  contradiction

theorem FamilyLinks.tabulate {x : Board} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
    {w : Deck} {c : Mem ℕ}
    (a : FamilyLinks S Z d) (q : Reads w x v c) (h : Ready x R S) :
    Links w Z (refOf (Z:=Z) R S d) := by
  refine ⟨a.live,fun i y e => ?_,fun i _ y e => ?_,?_⟩
  · obtain ⟨k,_,m,_,u⟩ := refOf_some e
    exact a.parent _ m _ u
  · obtain ⟨k,rfl,m,b,_⟩ := refOf_some e
    rw [Deck.flex,q.card]
    simp [Board.card,h.live,m,← Bool.not_eq_true,h.head]
    exact Ne.symm b
  intro i _ j _ r y z t l
  obtain ⟨s,rfl,m,_,e⟩ := refOf_some t
  obtain ⟨k,rfl,p,_,u⟩ := refOf_some l
  rw [Deck.owner,Deck.owner,q.card,q.card] at r
  apply a.separate _ m _ p _ _ _ e u
  change x.owner s.val ≠ x.owner k.val at r
  rw [h.owner,h.owner] at r
  exact fun b => r (congrArg (fun i => (R.hub i).val) b)

end NR53.Packing
