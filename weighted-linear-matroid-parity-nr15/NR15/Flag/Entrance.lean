import NR15.Flag.EntryProbe
import NR15.Flag.EntryRow

/-! The row supplied to the monochromatic pass is indexed by a
white physical axis. The other pass consumes dark rows and trials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

abbrev ProbeData (F : Type) := (Grid F × Grid F) × Mem F
def rebase (n m : ℕ) :=
  Numerical.scatter m (fun i => n+i) id (fun _ => 0)
def order (u : Station F) := Level.width (Fold.Panel.cabinet u.1.1)
def height (w : Place F) := Slice.length (Fold.Panel.cabinet w.1) (depth w) (pivot w)
def requestAt (u : Station F) (Y : ProbeData F) (Z : TagTree.Array) : Deck.Dock F :=
  ((rows u,select u.1),((rebase u.2.1 (order u),Y.1),Y.2),
    (u.2.1 + order u,height u.1),Z)

structure Probed (b₀ : Level.Sound N x) (a : Fold.Slot x) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (M : Fold.Panel F) (Y : ProbeData F) : Prop where
  trial : Reads b₀ a n ξ γ ψ false (trialProbe N (M,a.val)) Y.2
  left : ∀ i ∈ Fold.Light b₀ a, i.val < Level.count x →
    Reads b₀ a n ξ γ ψ false (pairProbe (M,a.val) (ψ i)) (Y.1.1 i.val)
  right : ∀ i ∈ Fold.Light b₀ a, Level.count x ≤ i.val →
    Reads b₀ a n ξ γ ψ true (pairProbe (M,a.val) (ψ i)) (Y.1.2 i.val)

theorem offset {i : ℕ} (e : i < N) : rebase n N (n+i) = i :=
  Numerical.scatter_on e fun _ _ h => (Nat.add_left_cancel h).symm

include r in
theorem order_eq : order (D₁) = N := by
  change Level.width (Fold.Panel.cabinet M) = N
  rw [r.same]
  exact r.sound.dim

include r c in
theorem height_eq : height (b₁) = (h (R.hub k)).1 := by
  rw [height,depth_at r c,pivot_at r c]
  change Slice.length (Fold.Panel.cabinet M) _ _ = _
  rw [r.same,Slice.length,Fold.thin_pileAt,c.u.slice.pile c.room.le]
  rfl

end Bottom
end NR15.Flag.Ordered
