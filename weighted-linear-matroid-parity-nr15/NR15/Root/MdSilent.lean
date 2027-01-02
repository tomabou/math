import NR15.Root.MdWinter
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


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}

inductive Silent (μ : Archive F (Fin n)) (θ : Fin n → Fin n) (π χ : Fin n → ℤ)
    (Γ : V → Upper (Fin n)) (start : V → ℕ) (time : V → ℤ) (cards : V → Ticket F n) :
    ℕ → Upper (Fin n) → Finset V → FamilyOut F (Fin n) → Op → Prop
  | void {o : ℕ} :
      Silent μ θ π χ Γ start time cards o (.real .void) ∅ (neutral F (Fin n)) (LinearEquiv.refl _ _)
  | chosen (g : V) (u : Lock μ (start g) (Γ g) θ π χ (time g) (cards g)) :
      Silent μ θ π χ Γ start time cards (start g) (.rise (time g) (Γ g))
        {g} (cards g).core (cards g).operator
  | merge {o : ℕ} {c d : Upper (Fin n)} {S T : Finset V}
      {P Q : FamilyOut F (Fin n)} {G H : Op}
      (left : Silent μ θ π χ Γ start time cards o c S P G)
      (right : Silent μ θ π χ Γ start time cards (o+c.nodes) d T Q H)
      (apart : Disjoint S T) (sep : Disjoint c.zone d.zone) :
      Silent μ θ π χ Γ start time cards o (.merge c d) (S ∪ T)
        (combine P Q) (G.trans H)

def offset (Γ : V → Upper (Fin n)) (slot : V → ℕ) (f : ℕ → ℕ) (g : V) :=
  f (slot g - (Γ g).nodes)

theorem Locked.pack (a : Locked κ θ π χ Γ slot time cards o c d S₀ τ Q A₀)
    (u : Cold κ μ Γ slot S₀ o d.nodes f) :
    ∃ e P G, Silent μ θ π χ Γ (offset Γ slot f) time cards (f o) e S₀ P G ∧
      e.zone ⊆ d.zone ∧ f (o+d.nodes) = f o+e.nodes := by
  induction a with
  | plain => exact ⟨_,_,_,.void,Set.empty_subset _,u.inert⟩
  | @freeze o g t b h =>
    have v : offset Γ slot f g = f o := by simp [offset,t]
    obtain ⟨w,z⟩ := Cold.whole t u
    refine ⟨_,(cards g).core,(cards g).operator,?_,Set.Subset.rfl,w⟩
    have y := b.relocate z
    rw [← v] at y ⊢
    exact .chosen g y
  | @merge o d₁ d₂ c₁ c₂ I J τ P Q G H l r t z x y =>
    obtain ⟨j,k⟩ := u.children l.layout r.layout
    obtain ⟨e,P',E,a,h,b⟩ := x j
    obtain ⟨e',Q',G',c,i,w⟩ := y k
    rw [b] at c w
    refine ⟨_,_,_,.merge a c t (z.mono h i),Set.union_subset_union h i,?_⟩
    rw [Upper.nodes,Upper.nodes,← Nat.add_assoc,w,Nat.add_assoc]
  | rise t _ _ _ _ _ _ _ _ _ _ _ x =>
    obtain ⟨v,h⟩ := u.before t.layout
    obtain ⟨e,P,G,t,p,w⟩ := x v
    exact ⟨e,P,G,t,p,by rw [Upper.nodes,← Nat.add_assoc,h,w]⟩

namespace Silent
variable (q : Silent μ θ π χ Γ start time cards o c S₀ Q A₀)
include q

theorem kept (h : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1) :
    Upper.Kept μ.Known true o c θ π π₁ χ Q A₀ := by
  induction q with
  | void => exact .real .void
  | chosen g u =>
    exact .adjust u.kept odd (fun i t => ⟨rfl,(h.visible g i t).symm,rfl,rfl⟩)
  | merge _ _ _ d x y => exact .merge x y d

theorem zone (j : Fin n) : j ∈ c.zone ↔ ∃ g ∈ S₀, j ∈ (Γ g).zone := by
  induction q with
  | void => simp [Upper.zone,Upper.full,Spin.Structure.zone]
  | chosen g => simp only [mem_singleton,exists_eq_left]; rfl
  | @merge o c d S T P Q G H _ _ _ _ x y =>
    change (j ∈ c.zone ∨ j ∈ d.zone) ↔ _
    rw [x,y]
    simp only [mem_union]
    grind

theorem fits (u : Freeze Γ time cards π π₁ ρ) (odd : ∀ i, χ i % 2 = 1)
    (h : ∀ g ∈ S₀, FitsInside (.stretchBy (time g) (Γ g).full) (cards g).operator C) :
    FitsInside c.full A₀ C := by
  induction q with
  | void =>
    intro i j t
    exact False.elim t
  | chosen g => exact h g (mem_singleton_self _)
  | @merge o c d S T P Q G H l r _ z x y =>
    have m : FitsInside (.merge c.full d.full) (G.trans H) (Spin.physical (form (G.trans H))) :=
      fun _ _ _ => rfl
    obtain ⟨e,w⟩ := m.join (l.kept u odd).clean.build.confined (r.kept u odd).clean.build.confined z
    have a := x (fun g k => h g (mem_union_left _ k))
    have b := y (fun g k => h g (mem_union_right _ k))
    intro i j t
    rcases t with k|k
    · exact (e i j k).symm.trans (a i j k)
    · exact (w i j k).symm.trans (b i j k)

end Silent

end NR53.Wedge.Spin.Deferred.Nested
