import NR15.Flag.EntranceDock

/-! The large tensor dimensions are paid against light dimensions
on the opposite side. All displayed budgets are logical. -/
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

def sideSize (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  #(Fold.Light b₀ a)
def darkSize (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  #(Fold.black x (Fold.Light b₀ a))
def price (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  ((N+1)*(darkSize b₀ a+2)+(sideSize b₀ a+2)*(Level.count x+1)) * NR15.Root.TF.scale N

theorem enough_arms (b₀ : Level.Sound N x) (a : Fold.Slot x) :
    3 ≤ #(Fold.Core b₀ a) := by
  obtain ⟨i,j,u,v,b,t,e⟩ := Fold.wide (p:=b₀) (Fold.depth b₀ a) le_rfl
  have w : ({i,j,Fold.hub b₀ a} : Finset (Fin N)) ⊆ Fold.Core b₀ a := by
    simp [Finset.insert_subset_iff,Fold.in_core,u,v,Fold.in_core.mp (Fold.bottom b₀ a)]
  have p : #({i,j,Fold.hub b₀ a} : Finset (Fin N)) = 3 := by simp [e,t,b]
  exact p.symm.trans_le (card_le_card w)

theorem card_black (x : Cabinet F) (S : Finset (Fin N)) :
    #(Fold.black x S) ≤ Level.count x := by
  let i : ↥(Fold.black x S) → Fin (Level.count x) :=
    fun j => ⟨j.val.val,(mem_filter.mp j.prop).2⟩
  have h : Function.Injective i := fun _ _ e => Subtype.ext
    (Fin.ext (congrArg (@Fin.val (Level.count x)) e))
  simpa using Fintype.card_le_of_injective i h

theorem full_count (b₀ : Level.Sound N x) (a : Fold.Slot x) :
    #(Fold.Core b₀ a) ≤ N := by simpa using card_le_univ (Fold.Core b₀ a)

include r c light mounted
theorem width_eq : Fintype.card (TF.Cells C) = #(Fold.Core r.sound a) :=
  (assign_actual r c mounted light).size r c

include best
theorem price_le :
    NR15.Root.TF.fee (TF.heavyArms C b) (TF.charcoal C) N ≤ price r.sound a := by
  have h := assign_actual r c mounted light
  have t := (h.size r c).trans_le (full_count r.sound a)
  have d := (h.dark_count r c light.white).trans (card_black _ _)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.mul_le_mul (Nat.succ_le_succ t) (Nat.succ_le_succ (h.dark_quota r c best light.white)))
    (Nat.mul_le_mul (Nat.succ_le_succ (h.quota r c best light.white)) (Nat.succ_le_succ d)))

end Bottom
end NR15.Flag.Ordered
