import NR15.Flag.ZoneProtect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N}
open Menu

variable {W : Mem (Menu.Page F)} (a : Sequence s uid n A D)
    (b : Protected K r n A D)
    (g : ∀ t < n, Offers s uid (A t) (D t) (W t))

theorem Sequence.base_mono (x : i ≤ j) (z : j ≤ n) (w : Sequence s uid n A D) :
    (A i).base ≤ (A j).base := by
  induction j with
  | zero => obtain rfl := x.antisymm (Nat.zero_le _);exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le x with p|p
    · exact (ih (Nat.le_of_lt_succ p) (by omega)).trans (w.step j z).up
    rw [p]

namespace Protected
include b g

theorem region (z : t < n) (v : i ∈ Tile.names (first (W t)).1) :
    (¬Zone.Quiet K i ∧ i < named (D t) ∧ ∀ j < t, named (D j) ≤ i) ∨
    (Zone.Quiet K i ∧ (A t).base ≤ i ∧ i < (A (t+1)).base) := by
  rcases (g t z).origin false false true i v with ⟨y,p,_⟩ | ⟨_,_,item,y,u,l,m,p⟩
  · have h := (b.each _ z).links i y p
    exact .inl ⟨h.1,h.2,b.linksAbove z p⟩
  have h := (b.each _ z).pairs _ _ _ _ _ _ p
  exact .inr ⟨Zone.quiet h.1,h.2⟩

include a
theorem separated (j : ℕ) (x : t < j) (z : j < n)
    (v : i ∈ Tile.names (first (W t)).1) (p : i ∈ Tile.names (first (W j)).1) :
    False := by
  rcases b.region g (x.trans z) v with h|h <;> rcases b.region g z p with y|y
  · exact h.2.1.not_ge (y.2.2 _ x)
  · exact h.1 y.1
  · exact y.1 h.1
  exact h.2.2.not_ge ((a.base_mono x z.le).trans y.2.1)

theorem presentation : Presents s uid n A D W where
  single := g
  unique := by
    intro t z j x i v p
    rcases lt_trichotomy t j with e|e|e
    · exact (b.separated a g _ e x v p).elim
    · exact e.symm
    exact (b.separated a g _ e z p v).elim
end Protected

end NR15.Flag.Aux.Station

