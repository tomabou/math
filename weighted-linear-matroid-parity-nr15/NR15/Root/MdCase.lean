import NR15.Root.MdLock
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}

def Documented (κ : Archive F (Fin n)) (θ : Fin n → Fin n) (π χ : Fin n → ℤ)
    (Γ : V → Upper (Fin n)) (slot : V → ℕ) (time : V → ℤ)
    (cards : V → Ticket F n) :=
  ∀ g, Lock κ (slot g - (Γ g).nodes) (Γ g) θ π χ (time g) (cards g)

namespace Locked
variable {a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀}

theorem separate (w : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀) :
    d.Separate := by
  induction w with
  | plain => trivial
  | freeze g h u =>
    exact u.kept.clean.build.separate
  | merge _ _ _ y h k => exact ⟨h,k,y⟩
  | rise _ _ _ _ _ _ _ _ _ _ _ _ y => exact y

theorem records (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀) :
    Documented κ θ π χ Γ slot time cards :=
  fun _ => a.sub (mem_univ _)

def ledger (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀) : Base V n :=
  ⟨fun g => (cards g).axis,fun g => (Γ g).zone,fun g => (cards g).price,χ,
    fun g => (a.records g).pin,
    fun i j => a.layout.section_of (mem_univ i) a.separate (mem_univ j)⟩

theorem saved (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (u : d.uniform χ) (f : ∀ i, χ i % 2 = 1) :
    Saved a.ledger θ π Γ (fun g => (cards g).operator) (fun g => (cards g).core) := by
  refine ⟨f,fun _ => rfl,fun g => (a.layout.uniform u).2 g (mem_univ g),?_⟩
  intro g
  obtain ⟨P,G,A,v,h,t,_,pin,al,leg,off,_,small,_,all,_,core,op⟩ := a.records g
  refine ⟨true,P,G,A,v,h,t.clean.build,leg,al,isolated pin off small,op,core,?_⟩
  rw [core]
  exact all 1 (by norm_num)

end Locked

/-- The visible input fees and point names freeze at the chosen stage.
All axes outside a frozen interval retain their old prices. -/
structure Freeze (Γ : V → Upper (Fin n)) (time : V → ℤ) (cards : V → Ticket F n)
    (π ρ' : Fin n → ℤ) (θ' : Fin n → Fin n) : Prop where
  name : ∀ g i, i ∈ (Γ g).zone → θ' i = (cards g).axis
  visible : ∀ g i, i ∈ (Γ g).zone →
    ρ' i = stretch (cards g).price (cards g).axis (time g) i
  cold : ∀ i, (∀ g, i ∉ (Γ g).zone) → ρ' i = π i

theorem Freeze.exists_form (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀) :
    ∃ π₁ ρ, Freeze Γ time cards π π₁ ρ := by
  let L : Fin n → Set V := fun i => {g | i ∈ (Γ g).zone}
  let f (i : Fin n) := if h : (L i).Nonempty then (cards h.choose).axis else i
  let p (i : Fin n) := if h : (L i).Nonempty then
    stretch (cards h.choose).price (cards h.choose).axis (time h.choose) i else π i
  have y (g : V) (i : Fin n) (q : i ∈ (Γ g).zone) (w : (L i).Nonempty) :
      w.choose = g := by
    by_contra h
    exact Set.disjoint_left.mp (a.ledger.apart _ _ h) w.choose_spec q
  refine ⟨p,f,⟨?_,?_,?_⟩⟩
  · intro g i w
    have h : (L i).Nonempty := ⟨g,w⟩
    rw [show f i = _ from dite_eq_left h,y g i w h]
  · intro g i w
    have h : (L i).Nonempty := ⟨g,w⟩
    rw [show p i = _ from dite_eq_left h,y g i w h]
  intro i h
  exact dite_eq_right (fun a : (L i).Nonempty => h _ a.choose_spec)

theorem Locked.fresh_sync (a : Locked κ θ π χ Γ slot time cards o c d univ τ Q A₀)
    (h : Freeze Γ time cards π π₁ ρ) :
    Synced (.refl _) a.ledger (starter F a.ledger) c ρ π₁ χ := by
  refine ⟨starter_valid F a.ledger,?_,?_⟩
  · intro g
    exact ⟨time g,(Γ g).full,(a.layout.every (mem_univ g)).2.2,
      ⟨fun i _ => ⟨i,rfl⟩,fun _ => .rfl,h.name g,
      fun i q => by rw [show (starter F a.ledger g).pin = a.ledger.axis g from rfl,edge_self]; exact h.visible g i q,
      fun i q => by rw [show (starter F a.ledger g).pin = a.ledger.axis g from rfl,edge_self];rfl⟩⟩
  intro i f
  obtain ⟨g,_,v⟩ := a.layout.filling.complete f
  exact ⟨g,v⟩

end NR53.Wedge.Spin.Deferred.Nested
