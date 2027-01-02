import NR15.Flag.WarmServed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N (Fin m)}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M (Fin m')}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']


open NR15.Tier NR53.Packing Bottom
variable {a : Fold.Slot x} {a' : Fold.Slot y} {P₀ P₁ : Fold.Panel F}
    (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
    (c : Bottom r.sound a A τ f pay Y T z q k)
    (c' : Bottom r'.sound a' A' τ' f' pay' Y' T' z' q' k')
    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u l : ChildrenAt z k} {a₁ : Fold.Slot x} {a₂ : Fold.Slot y}
    (v : Relation z k z' k' σ I)
    {w : Log} {hit : Set (Fin N)}
    (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
    (t : Ridge.Lift r.sound r'.sound w σ a a')
    {n n' : ℕ} {H₀ H₁ : Mem Card} {w₀ w₁ : Wharf.Route}
    (leg : Legs x w σ P₀ P₁ w₀.1 w₁.1)
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "boat₀" => ((((P₀,Fin.val a),n,H₀),w₀) : Wharf.Form F)
local notation "boat₁" => ((((P₁,Fin.val a'),n',H₁),w₁) : Wharf.Form F)
local notation "j₀" => (tip l)
local notation "j₁" => (tip (I l))

variable {Q₀ : Mix.Reg F N} {Q₁ : Mix.Reg F M}
    {π : (Fin N → F) →ₗ[F] (Fin M → F)}


variable {s₀ : Mem ℕ} {s₁ : Mem ℕ}
    {D₀ : Fin N → Fin N → F} {D₁ : Fin M → Fin M → F}
    {X₀ : ∀ j, Fin (d j).n → Fin N → F}
    {X₁ : ∀ j, Fin (d' j).n → Fin M → F}
    {E : Pullback F N} {E' : Pullback F M}
    {tableL : Mix.Reg F N} {tableR : Mix.Reg F M}
    {Y₀ : Fin N → Fin N → F} {Y₁ : Fin M → Fin M → F}
    {Δ₀ Δ₁ : ℤ}
    (box : Subtable tableL s₀ Q₀ Y₀) (box' : Subtable tableR s₁ Q₁ Y₁)
    (route : Ridge.Exchange x y r.sound a a' E E' σ π)
    (time : Fold.top a + Fold.bot a' = Fold.top a' + Fold.bot a)

local notation "t₀" => (Fold.bot a + 1)
local notation "t₁" => (Fold.bot a' + 1)
local notation "world₀" => (E t₀)
local notation "world₁" => (E' t₁)
local notation "zone₀" => (extension a p₀ u)
local notation "zone₁" => (extension a' p₁ (I u))
local notation "table₀" => (Foam.lines s s₀ zone₀ (world₀ ∘ D₀))
local notation "table₁" => (Foam.lines s' s₁ zone₁ (world₁ ∘ D₁))
local notation "addr₀" => (Wharf.addr boat₀ d Bottom.name)
local notation "addr₁" => (Wharf.addr boat₁ d' Bottom.name)
local notation "outside₀" => (Core.View.externalArms E (Fold.bot a) d u addr₀ X₀)
local notation "outside₁" => (Core.View.externalArms E' (Fold.bot a') d' (I u) addr₁ X₁)
local notation "input₀" => (Core.View.enter (Fold.bot a) d u D₀ X₀ (Wharf.target boat₀) Δ₀ n)
local notation "input₁" => (Core.View.enter (Fold.bot a') d' (I u) D₁ X₁
  (Wharf.target boat₁) Δ₁ n')
local notation "paired₀" => (Vessel.Coupled x y E E' σ π input₀ input₁)

namespace Relation

include r r' c v box box' route time

theorem moved_arms
    {B₀ B₁ : TagTree.Array}
    {K₀ : ChildrenAt z k → ℕ} {K₁ : ChildrenAt z' k' → ℕ}
    {o : ℕ}
    (a₀ : ∀ l, Bundle.Resides (d l) (Bottom.prior (boat₀).1 (name l)) Fin.val B₀ n (K₀ l))
    (a₁ : ∀ l, Bundle.Resides (d' l) (Bottom.prior (boat₁).1 (name l)) Fin.val B₁ n' (K₁ l))
    (s₀' : Wharf.Spec boat₀ d name u o)
    (supplied : ∀ l, l ≠ u → Wharf.Served Q₀ Q₁ π boat₀ boat₁ (name l) (name (I l)))
    (packets : ∀ l, Wharf.packet boat₁ (name (I l)) = Wharf.packet boat₀ (name l))
    (stored : Bundle.Stores (d u) (Wharf.target boat₀))
    (stored' : Bundle.Stores (d' (I u)) (Wharf.target boat₁))
    (arms : ∀ j, Under x t₀ (tip j) s (d j) (X₀ j))
    (inside : paired₀)
    (f₀ : outside₀ ≤ tableL) (f₁ : outside₁ ≤ tableR) :
    ∀ j (i : Fin (d j).n) (i' : Fin (d' (I j)).n), i.val = i'.val →
      X₁ (I j) i' = send F σ (X₀ j i) := by
  intro j i i' eq
  have bound (b) (l : X₀ j i b ≠ 0) : b ∈ Fold.Core p₀ a := by
    have m := (arms j).loc i b l
    exact (mem_filter.mp ((c.cell j).mpr ((c.u.child c.room j _).mp m))).1
  apply (route.post p₀ (X₀ j i) bound _ time).mp
  by_cases h : j = u
  · subst j; exact inside.value stored stored' _ _ eq
  have wires := supplied j h
  have e : addr₁ ⟨I j,some i'⟩ = addr₀ ⟨j,some i⟩ := by
    rw [← Wharf.get_arm (u:=boat₁) (l:=I j) a₁ i',← Wharf.get_arm (u:=boat₀) (l:=j) a₀ i,
      packets,eq]
  have b : WireAt Q₀ Q₁ π (addr₀ ⟨j,some i⟩) := by
    change WireAt _ _ _ (Wharf.arm boat₀ (name j) i.val)
    rw [s₀'.for_others h]
    exact wires.reads _ (i.isLt.trans_eq (a₀ j).len.symm)
  exact box.forward box' b (f₀ _ _ _ ⟨j,i,h,.inl rfl,rfl,rfl⟩)
    (f₁ _ _ _ ⟨I j,i',I.injective.ne h,.inl rfl,e,rfl⟩)

end Relation
end NR15.Flag.Aux
