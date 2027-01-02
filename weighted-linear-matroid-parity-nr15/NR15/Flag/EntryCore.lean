import NR15.Flag.EntryDelivered

/-! A complete core invocation, including the accounting for label
expansion and the transfer to arbitrary future chronological probes. -/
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

include r c light mounted best link past probes chosen ok
theorem core_solution :
    ∃ B d P,
      Invoke J ((D₁),Y,Z) B (issued M r.sound a) ∧
      Delivered r.sound a y s n U₀ Z ξ γ ψ B d P := by
  obtain ⟨B,d,t,u,v,h,g,i,m⟩ := solution r light c mounted best link past probes chosen ok
  have q : Invoke J ((D₁),Y,Z) B (issued M r.sound a) := by
    refine ⟨Nat.cast_le.mpr ?_,Nat.cast_le.mpr ?_,t,u,v.trans (Nat.cast_le.mpr ?_)⟩
    · change order (D₁) ≤ _
      rw [order_eq r]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  have e := tag_cost r light c mounted best
  refine ⟨B,d,_,q,h,m,g.keep.grow (fun _ _ => rfl) le_rfl
    (Nat.le_sub_of_add_le e),i,inlet r light c mounted link past b,g.flow,?_,g.quiet,?_⟩
  · intro u
    have p := (assign_actual r c mounted light).tickets r c best light.white u
    have l := Nat.mul_le_mul_right (NR15.Root.TF.scale N + 6) (Nat.succ_le_succ p)
    exact ⟨(g.fee u).made.trans l,(g.fee u).changes.trans l,(g.fee u).effort.trans (Nat.cast_le.mpr l)⟩
  intro u φ A₁ q
  have p : TF.readsAt C (number (D₁) θ₀) u φ A₁ := by
    intro j w
    rw [c.here]
    exact values r light c mounted link past q j w
  exact ⟨g.acts _ _ _ p,g.shows _ _ _ p⟩

end Bottom
end NR15.Flag.Ordered
