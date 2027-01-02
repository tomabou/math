import NR15.Flag.FoamShore
import NR15.Flag.FoamLines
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

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {θ : d.Slot → Fin N}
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
    (shape : Spec (((M,a.val),n,U₀),p₀) C name b r₀)
    (low : n ≤ beginAt p₀)
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux NR15.Flag.Numerical

variable {ξ : Mem ℕ} {E : Pullback F N} {X : ∀ l, Fin (C l).n → Fin N → F}
    {D₀ : Fin N → Fin N → F} {e₀ : Bool} {h₁ : ℕ}
    (same₀ : center p₀ = name b)
    (keep₀ : ∀ l, l ≠ b → Bundle.Stores (C l)
      (prior ((M,a.val),n,U₀) (name l)))
local notation "external₀" => (Core.View.externalArms E (Fold.bot a) C b at₀ X)

variable (keys₀ : ∀ i : Fin N, ξ i.val = Zone.physical (Aux.Wharf.N p₀) i.val)

def outRows (w : Place F) (u : ℕ) :=
  Foam.pick (fun i => decide (owner w i ≠ u)) (Fold.core (lists w))

def extension (a : Fold.Slot x) (p : Level.Sound N x) (b : ↥(TF.Children z k)) :=
  Fold.Core p a \ Fold.Cell p a (tip b)

def pending (u : Aux.Wharf.Form F) (ξ : Mem ℕ) (rows : ℕ) :=
  Mix.union (Foam.seats ξ rows (outRows u.1.1 (center u.2))) (Foam.side u)

local notation "layer₀" => (E (Fold.bot a+1))
local notation "extras₀" => (extension a (Profile.sound r) b)
local notation "early₀" => (Foam.lines s ξ extras₀ (layer₀ ∘ D₀))
local notation "ports₀" => (early₀ ⊔ external₀)
include r c

theorem out_listed :
    Fold.Names (outRows (M,a.val) (name b)) extras₀ := by
  unfold outRows
  have v := Foam.pick_names (r.more a).core
    (fun i => decide (owner (M,a.val) i ≠ name b))
  have t : (Fold.Core r.sound a).filter
      (fun i => decide (owner (M,a.val) i.val ≠ name b) = true) = extras₀ := by
    ext i
    rw [mem_filter,extension,mem_sdiff,decide_eq_true_eq,tip,c.cell b]
    refine and_congr_right fun m => ?_
    obtain ⟨l,e⟩ := c.cover i (c.site.mp m)
    rw [owner_at r c e,e]
    exact not_congr (show name l = name b ↔ l.val = b.val from
      distinguish.eq_iff.trans Subtype.val_injective.eq_iff.symm)
  rw [t] at v
  exact v

include best in
theorem out_thin : extras₀ ⊆ Fold.Light r.sound a := by
  intro i h
  obtain ⟨m,g⟩ := mem_sdiff.mp h
  obtain ⟨l,e⟩ := c.cover i (c.site.mp m)
  exact c.side best e (fun u => g ((c.cell b).mpr (u ▸ e)))

include light mounted best same₀ in
theorem all_ports :
    Foam.Exactly r.sound a ports₀ (pending boat₀ ξ (Level.count x)) := by
  have h := out_listed (b:=b) r c
  rw [← same₀] at h
  exact Foam.join h light (out_thin r c best) _ _
    (arm_records r c same₀ (fun i _ => (mounted i).stores.toStores))
    (arm_size r light c mounted best same₀)

include keys₀ in
theorem many_ports : outer a C b boat₀ D₀ X E ≤ ports₀ := by
  rintro d j v ⟨⟨l,_|i⟩,m,g,rfl,rfl⟩
  · have e : l ≠ b := m
    have y := (c.cell l).mpr (z.hubs.own l.val)
    have q : tip l ∈ extras₀ :=
      mem_sdiff.mpr ⟨(mem_filter.mp y).1,
        fun p => e (Subtype.ext ((z.hubs.own l.val).symm.trans ((c.cell b).mp p)))⟩
    exact .inl ⟨_,q,keys₀ _,g.imp_right of_decide_eq_true,rfl⟩
  exact .inr ⟨l,i,m,g.imp_right of_decide_eq_true,rfl,rfl⟩

end Bottom
end NR15.Flag.Ordered
