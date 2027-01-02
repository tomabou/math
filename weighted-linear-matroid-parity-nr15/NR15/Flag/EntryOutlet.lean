import NR15.Flag.EntryPair

/-! A completed slot emits a card, two replay stages and a
short list of extra white input columns. These data suffice to
replay every subsequently requested functional. -/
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

variable (a₀ : Layout r.sound a I)
    (record : Delivered r.sound a y s n U₀ Z ξ γ ψ B d P₀)
    (pre : prePale r.sound a n ξ γ ψ M I Y₀)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
local notation "X₁" => paleArray (M,a.val,I) N n B Y₀
local notation "V₁" => Slip.plan (X₁)


abbrev Extras (F : Type) := ℕ × Mem (Batch.Fix F)
abbrev Outlet (F : Type) := (Card × TagTree.Array) × Bundle.Plans F × Extras F

def swatch (w : Place F) (p : Bundle.Packet) : Palette.Sample :=
  ((Fold.body (lists w),pivot w,Level.count (Fold.Panel.cabinet w.1)),p)
def release (w : Place F) (g : Bundle.Plans F) (z : Batch.Output F) (k : ℕ) : Outlet F :=
  (((z.1.1,Palette.remap (swatch w z.1.1)),z.1.2),g,k,z.2)
def action (o : Outlet F) (u : Bool) := if u then o.2.1.2 else o.2.1.1
def suffix (o : Outlet F) := o.2.2
def finalSlot (t : Slip.Ticket F) (n : ℕ) (B : Bundle.Block F) (Y₀ : Grid F) :=
  let w := (t.1,t.2.1)
  let X := paleArray t (Level.width (Fold.Panel.cabinet t.1)) n B Y₀
  release w B.2.1 (Batch.run (Slip.plan X)) (2*t.2.2.1)

def based (e : Extras F) (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  ∀ j < e.1, (∃ i ∈ Fold.Light b₀ a, (e.2 j).2.1 = i.val) ∧
    (∃ i ∈ Fold.Light b₀ a, (e.2 j).2.2 = i.val)
def patched (e : Extras F) (N n : ℕ) (u : Bool) (φ : Dual F (Fin N → F)) (Y : Mem F) :=
  u = false → ∀ j < e.1, Y (n+2*N+j) = φ (Batch.vector N (e.2 j))

def budgetAt (b₀ : Level.Sound N x) (a : Fold.Slot x) (u : Bool) :=
  spending b₀ a u + (if u then 0 else 2*#(Fold.Light b₀ a))

structure Solved (b₀ : Level.Sound N x) (a : Fold.Slot x)
    (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (n : ℕ) (U₀ : Mem Card) (Z : TagTree.Array)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (o : Outlet F) (d : Ledger F N (Fin m)) (P : Bundle.Packet)
    (θ : d.Slot → Fin N) : Prop where
  frame : Manifest x y s (Fold.top a) (Fold.hub b₀ a) d o.1.1 o.1.2
    (advance N n) (limit b₀ a) θ
  grows : TagTree.Agrees Z o.1.2 n
  size : d.n+1 = #(Fold.Body b₀ a)
  pack : Inlet b₀ a n U₀ P
  extra : based (suffix o) b₀ a
  width : (suffix o).1 ≤ 2*#(Fold.Light b₀ a)
  flow : ∀ u, Bundle.Flow P o.1.1.1 u (n+N) (action o u)
  charged : ∀ u, Bundle.Charge o.1.1.1 u (n+N) (action o u) (budgetAt b₀ a u)
  quiet : ∀ u M j, ¬Script.marked (action o u) j →
    (j < n+N ∨ n+2*N ≤ j) → Script.change (action o u) M j = M j
  apply : ∀ u φ M, Reads b₀ a n ξ γ ψ u (Direct.erase (Fold.hub b₀ a) φ) M →
    patched (suffix o) N n u φ M →
    Script.Maps (action o u) M (Script.change (action o u) M) ∧
    Bundle.Shows d o.1.1.1 φ u (Script.change (action o u) M)

include r in
theorem room_eq : Level.width (Fold.Panel.cabinet M) = N := by rw [r.same]; exact r.sound.dim

include r in
theorem swatch_eq {p : Bundle.Packet} :
    swatch (M,a.val) p = ((Fold.body (Fold.Panel.lists M a.val),
      (Fold.hub r.sound a).val,Level.count x),p) := by
  rw [swatch,lists,pivot,dir,r.same,r.valid.dir]
  rfl

end Bottom
end NR15.Flag.Ordered
