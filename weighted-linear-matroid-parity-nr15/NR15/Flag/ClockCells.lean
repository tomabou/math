import NR15.Flag.ClockChild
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


open NR15.Flag.Aux.Wharf
variable {p₀ : Route} {r₀ : ℕ}
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux
variable {t₀ : Fold.Slot x → ℕ} {d₀ : ℕ} {l' : ↥(TF.Children z k)}
   (clock : Ridge.Clock r.sound t₀ d₀)
   (dims : N ≤ Aux.Wharf.N p₀)
   (bound : ∀ i : Fin N, Epoch.raw p₀.1 i.val < 3*Aux.Wharf.N p₀)
   (injective : Function.Injective (fun i : Fin N => Epoch.raw p₀.1 i.val))
   (prior₀ : ∀ q, Fold.Child r.sound a q →
      Crossing.support (U₀ q.val).1 false ⊆ Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ q)
local notation "live₀" => (Aux.Wharf.live boat₀)
local notation "K₀" => (Aux.Wharf.N p₀)
local notation "bin₀" => (Ridge.keepers K₀ (Profile.sound r) t₀)

include r c mounted prior₀ bound clock dims
theorem live_row (i : Fin (C l).n) :
    Zone.Quiet K₀ (live₀ (name l) i.val) ∧
      live₀ (name l) i.val < Ridge.address K₀ r.sound t₀ a := by
  rcases live_origin r c mounted prior₀ l i with v|⟨q,h,e,g⟩
  · have z := bound (θ₀ l (some i))
    rw [v]
    have y : 3*K₀ ≤ Zone.span K₀ := by unfold Zone.span; omega
    exact ⟨.inl (z.trans_le y),z.trans_le (y.trans (Zone.lower _ _ _))⟩
  exact ⟨Zone.quiet (Ridge.keeper g),clock.low dims h g⟩

include injective light
theorem live_unique (l l' : ↥(TF.Children z k)) (i : Fin (C l).n) (i' : Fin (C l').n)
    (e : live₀ (name l) i.val = live₀ (name l') i'.val) :
    l = l' ∧ i.val = i'.val := by
  have h : l=l' := by
    have b (i : Fin N) : Epoch.raw p₀.1 i.val < Zone.span K₀ := by
      have y := bound i
      unfold Zone.span;omega
    rcases live_origin r c mounted prior₀ l i with m|⟨q,h,t,d⟩ <;>
      rcases live_origin r c mounted prior₀ l' i' with n|⟨a',u,j,g⟩
    · have y : θ₀ l (some i) = θ₀ l' (some i') := injective (m.symm.trans (e.trans n))
      exact congrArg Sigma.fst ((assign_actual r c mounted light).inj
        (show placeOf θ₀ ⟨l,some i⟩ = placeOf θ₀ ⟨l',some i'⟩ from y))
    · exact (Zone.raw (b (θ₀ l (some i))) ((e.symm.trans m) ▸ Ridge.keeper g)).elim
    · exact (Zone.raw (b (θ₀ l' (some i'))) ((e.trans n) ▸ Ridge.keeper d)).elim
    have y := clock.branches dims h u (e ▸ d) g
    subst a'
    exact distinguish (congrArg Fin.val (t.symm.trans j))
  subst l'
  refine ⟨rfl,?_⟩
  change Aux.Wharf.live boat₀ (name l) i.val = Aux.Wharf.live boat₀ (name l) i'.val at e
  unfold Aux.Wharf.live at e
  split at e
  · have a : (cardAt (D₁) (name l)).2 i.val = (θ₀ l (some i)).val := (mounted l).pos.exact_pos _
    have b : (cardAt (D₁) (name l)).2 i'.val = (θ₀ l (some i')).val := (mounted l).pos.exact_pos _
    simp only [a,b] at e
    have y : θ₀ l (some i) = θ₀ l (some i') := injective e
    exact congrArg Fin.val (Option.some.inj ((mounted l).pos.inj y))
  exact (mounted l).stores.unique
    (mem_range.mpr (i.isLt.trans_eq (mounted l).stores.len.symm))
    (mem_range.mpr (i'.isLt.trans_eq (mounted l).stores.len.symm)) e

end Bottom
end NR15.Flag.Ordered
