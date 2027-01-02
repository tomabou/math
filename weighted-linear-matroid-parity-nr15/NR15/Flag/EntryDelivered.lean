import NR15.Flag.EntranceWeight
import NR15.Flag.EntranceInlet
import NR15.Flag.EntrancePaid

/-! Core output of a slot, with all properties needed by public
replay. Its logical witnesses do not appear in its input tape. -/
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
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k (limit r.sound) l) (θ₀ l))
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

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    {B : Bundle.Block F}

def spending (b₀ : Level.Sound N x) (a : Fold.Slot x) (u : Bool) :=
  (#(shade x (Fold.Light b₀ a) u)+2)*(NR15.Root.TF.scale N+6)

structure Delivered (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (n : ℕ) (U₀ : Mem Card) (Z : TagTree.Array)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (B : Bundle.Block F) (d : Ledger F N (Fin m)) (P : Bundle.Packet) : Prop where
  cell : AtCell x y s (Fold.bot a) (Fold.hub b₀ a) d
  size : d.n+1 = #(Fold.Core b₀ a)
  seen : Bundle.Resides d B.1 Fin.val B.2.2 (n+N+d.n) (limit b₀ a-4)
  grows : TagTree.Agrees Z B.2.2 (n+N)
  pack : Inlet b₀ a n U₀ P
  flow : ∀ u, Bundle.Flow P B.1 u (n+N) (Bundle.active B u)
  charged : ∀ u, Bundle.Charge B.1 u (n+N) (Bundle.active B u) (spending b₀ a u)
  quiet : ∀ u M j, ¬Script.marked (Bundle.active B u) j →
    (j < n+N ∨ n+N+d.n ≤ j) → Script.change (Bundle.active B u) M j = M j
  apply : ∀ u φ M, Reads b₀ a n ξ γ ψ u (Direct.erase (Fold.hub b₀ a) φ) M →
    Script.Maps (Bundle.active B u) M (Script.change (Bundle.active B u) M) ∧
    Bundle.Shows d B.1 φ u (Script.change (Bundle.active B u) M)

def issued (M : Fold.Panel F) (b₀ : Level.Sound N x) (a : Fold.Slot x) := N + (Fold.core (lists (M,a.val))).1 +
  price b₀ a

theorem list_length :
    (Fold.core (lists (b₁))).1 = #(Fold.Core r.sound a) :=
  ((r.more a).core.2).trans (card_image_of_injective _ Fin.val_injective)

end Bottom
end NR15.Flag.Ordered
