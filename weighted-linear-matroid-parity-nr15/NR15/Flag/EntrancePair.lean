import NR15.Flag.Entrance

/-! The computed data at physical indices satisfy the solver's
bilateral numeric-entry specification. -/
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

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

include r c light mounted best link past probes

theorem pair_at (i j : TF.Cells C) (v : i.1 ≠ b)
    (t : TF.charcoal C i = true ∨ TF.charcoal C j = true) :
    (if TF.charcoal C i then Y.1.1 (rebase n N (number (D₁) θ₀ i)) (number (D₁) θ₀ j)
    else Y.1.2 (rebase n N (number (D₁) θ₀ i)) (number (D₁) θ₀ j)) = TF.input C j i := by
  have h : held (b₁) (name i.1) ≠ true := by
    intro p
    obtain ⟨a',q,e⟩ := (held_eq r c).mp p
    exact v (unique (e.symm.trans (best.2 _ q)))
  have f : number (D₁) θ₀ i = n+(placeOf θ₀ i).val :=
    ite_eq_right (show retained (b₁) i ≠ true from fun g => h (Bool.and_eq_true _ _ |>.mp g).1)
  obtain ⟨a,e⟩ := default_wire r c mounted link past h
  rw [f,offset (Fin.isLt _),← both_at r c mounted i j,← e]
  split
  next p =>
    have m := probes.left _ a ((dark_iff r light c mounted i).mp p)
    exact values r light c mounted link past m j (Or.inl rfl)
  next p =>
    have m := probes.right _ a (le_of_not_gt (mt (dark_iff r light c mounted i).mpr p))
    exact values r light c mounted link past m j (Or.inr (t.resolve_left p))

end Bottom
end NR15.Flag.Ordered
