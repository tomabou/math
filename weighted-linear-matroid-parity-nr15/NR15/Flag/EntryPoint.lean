import NR15.Flag.EntryCore

/-! Discharge the calendar and all child eligibility conditions.
Only prior slots, physical probes and a saturated solver remain. -/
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

variable (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
include r light leaves room printed past probes ok

theorem with_layer (c : Bottom r.sound a A τ f pay y T z q k) :
    ∃ B d P,
      Invoke J ((D₁),Y,Z) B (issued M r.sound a) ∧
      Delivered r.sound a y s n U₀ Z ξ γ ψ B d P := by
  obtain ⟨b,best,p⟩ := selected r c
  choose C θ₀ mounts links using provision r light leaves room c printed
  exact core_solution r light c mounts best links past probes p ok

include calendar grows
theorem start :
    ∃ B d P,
      Invoke J ((D₁),Y,Z) B (issued M r.sound a) ∧
      Delivered r.sound a y s n U₀ Z ξ γ ψ B d P := by
  have e := grows (Fold.bot a) (Nat.zero_le _) (Fold.hub r.sound a)
    (Fold.wide (Fold.depth r.sound a) le_rfl)
  obtain ⟨U,H,u,D,R,p,h,P,T,z,q,b⟩ := calendar _ (Nat.zero_le _) ⟨_,e⟩
  have w := b.same (Fold.in_core.mp (Fold.bottom r.sound a))
  have c : Bottom r.sound a A τ f pay y T z q (R.ofAxis (Fold.hub r.sound a)) :=
    ⟨b,w,by rw [w];exact e⟩
  exact with_layer r light leaves room printed past probes ok c

end Bottom
end NR15.Flag.Ordered
