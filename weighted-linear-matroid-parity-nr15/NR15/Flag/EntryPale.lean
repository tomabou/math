import NR15.Flag.EntryReplay

/-! A bank of raw probes, stopped just before the slot,
delivers exactly the terminal columns of the required track. -/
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
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    {B : Bundle.Block F}

variable {I : Ids} {P₀ : Bundle.Packet}
    (hit : Delivered b₀ a y s n U₀ Z ξ γ ψ B d P₀)
    {Y₀ : Grid F}
open Pale


def paleAsk (t : Slip.Ticket F) (N : ℕ) (i : ℕ) := Probe.row N (Slip.query t i)

def prePale (b₀ : Level.Sound N x) (a : Fold.Slot x) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (M : Fold.Panel F) (I : Ids) (Y₀ : Grid F) :=
  ∀ j < 3*I.1, Reads b₀ a n ξ γ ψ true
    (Direct.erase (Fold.hub b₀ a) (paleAsk (M,a.val,I) N j)) (Y₀ j)

def paleArray (t : Slip.Ticket F) (N n : ℕ) (B : Bundle.Block F) (Y₀ : Grid F) : Slip.ArrayIn F :=
  (t,(B.1,n+2*N),Script.run (dark_test B t.2.2 Y₀),n+2*N,B.2.2)

variable (pre : prePale b₀ a n ξ γ ψ M I Y₀)
local notation "X₁" => paleArray (M,a.val,I) N n B Y₀

include hit pre in
theorem Delivered.replayed : Slip.Pays (X₁) d := by
  have m j e := hit.apply true (paleAsk (M,a.val,I) N j) (Y₀ j) (pre j e)
  intro j w
  change j < 3*I.1 at w
  change Bundle.Shows d B.1 _ true (Script.run (Script.single _ (3*I.1) Y₀) j)
  rw [Script.read_single (hit.flow true).listed (fun i e => (m i e).1) w]
  exact (m j w).2

include hit in
theorem Delivered.expand :
    Bundle.Resides d (Batch.handle (Slip.plan (X₁))).1 Fin.val (Batch.old (Slip.plan (X₁)))
      (Batch.base (Slip.plan (X₁))) (limit b₀ a-4) := by
  have u := full_count b₀ a
  rw [← hit.size] at u
  exact hit.seen.grow (fun _ _ => rfl) (show n+N+d.n ≤ n+2*N by omega) le_rfl

end Bottom
end NR15.Flag.Ordered
