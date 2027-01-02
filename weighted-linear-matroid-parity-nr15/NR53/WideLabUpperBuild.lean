import NR53.WideLabCut
import NR53.TidyPrice
import NR53.ReachTaped

/-! W.9. The exposed forest retains every real component, every cut and its positive length. Only the pin of a virtual leaf changes under exchange. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}

section

inductive Upper (I : Type)
  | real (α : Structure I)
  | cut (l : ℤ) (α : Structure I)
  | merge (c d : Upper I)
  | rise (l : ℤ) (c : Upper I)

namespace Upper

def full : Upper I → Structure I
  | .real α => α
  | .cut l α => .stretchBy l α
  | .merge c d => .merge c.full d.full
  | .rise l c => .stretchBy l c.full

def zone (c : Upper I) := c.full.zone

def hidden : Upper I → Set I
  | .real _ => ∅
  | .cut _ α => α.zone
  | .merge c d => c.hidden ∪ d.hidden
  | .rise _ c => c.hidden

def uniform : Upper I → (I → ℤ) → Prop
  | .real α,s => α.uniform s
  | .cut ..,_ => True
  | .merge c d,s => c.uniform s ∧ d.uniform s
  | .rise _ c,s => c.uniform s

theorem hidden_subset (c : Upper I) : c.hidden ⊆ c.zone := by
  induction c with
  | real => exact Set.empty_subset _
  | cut => exact Set.Subset.refl _
  | merge _ _ a b => exact Set.union_subset_union a b
  | rise _ _ a => exact a

end Upper

end

/-! W.9. On every cut, the support is exactly the symmetric difference of the old and new singleton pins. -/
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}

def Changed (ρ ρ' : I → I) (Z : List I) : Upper I → Prop
  | .real α => α.Closed Z
  | .cut _ α => ∃ j ∈ α.zone, ∃ k ∈ α.zone, ∀ i ∈ α.zone,
      ρ i = j ∧ ρ' i = k ∧ (i ∈ Z ↔ j ≠ k ∧ (i = j ∨ i = k))
  | .merge c d => Changed ρ ρ' Z c ∧ Changed ρ ρ' Z d
  | .rise _ c => Changed ρ ρ' Z c

theorem Changed.congr (v : c.Changed ρ ρ' Z)
    (e : ∀ i ∈ c.zone, ρ i = φ i ∧ ρ' i = φ' i ∧ (i ∈ Z ↔ i ∈ Z')) :
    c.Changed φ φ' Z' := by
  induction c with
  | real α =>
    exact (show α.Closed Z from v).replace (fun i h => (e i h).2.2)
  | cut l α =>
    obtain ⟨j,u,k,t,r⟩ := v
    refine ⟨j,u,k,t,fun i g => ?_⟩
    exact ⟨(e i g).1.symm.trans (r i g).1,(e i g).2.1.symm.trans (r i g).2.1,
      (e i g).2.2.symm.trans (r i g).2.2⟩
  | merge a b m n =>
    rw [Changed] at v ⊢
    exact ⟨m v.1 (fun i g => e i (.inl g)),n v.2 (fun i g => e i (.inr g))⟩
  | rise _ _ a => exact a v e

/-! W.9. The invariant at a virtual leaf contains all its partner directions. A real component retains its full strong dictionary. -/
inductive Build (r : Bool) :
    Upper I → (I → I) → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | real {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (u : Built r α π p s P₀ A₀) :
      Build r (.real α) ρ π p s P₀ A₀
  | cut {α : Structure I} {ρ : I → I} {π p s : I → ℤ} {l : ℤ} {j : I}
      (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
      (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1) :
      Build r (.cut l α) ρ π p s (leaf F p s j α.zone) (LinearEquiv.refl _ _)
  | merge {c d₀ : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Build r c ρ π p s P₀ A₀) (v : Build r d₀ ρ π p s P₁ A₁)
      (e : Disjoint c.zone d₀.zone) :
      Build r (.merge c d₀) ρ π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {c : Upper I} {ρ : I → I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      {l : ℤ} {j : I} {v : I → F} {h : v j = 1} {A : Form F (I → F)}
      (child : Build r c ρ π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ c.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ c.zone, A.val (axis F i) = 0)
      (small : ∀ i ∉ c.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j c.zone)) :
      Build r (.rise l c) ρ π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {c : Upper I} {ρ ρ' : I → I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Build r c ρ π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ c.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
      Build r c ρ' π' q t P₀ A₀

/-! W.9. The ordinary exterior bounds and locality hold on an arbitrary exposed forest. -/
theorem Build.good (u : Build r c ρ π p s P₀ A₀) : ValidAt c.zone P₀ p s := by
  induction u with
  | real e => exact e.good
  | @cut α ρ π p s l j _ pin _ _ o =>
    have f := leaf_exposed (F:=F) (p:=p) (j:=j) (L:=α.zone) o
    exact ⟨⟨f.empty,f.bound,rfl⟩,leaf_place pin⟩
  | merge _ _ _ h k => exact h.both k
  | @raise α ρ π p s P₀ A₀ l j v h A _ pos held _ _ off small _ all m =>
    have f := all _ pos
    refine ⟨⟨f.empty,f.bound,rfl⟩,?_⟩
    rintro w b _ _ ⟨x,y,g,rfl,rfl⟩
    exact (isolated (h:=h) held off small).inside (Set.Subset.refl _) (m.located g)
  | adjust _ _ eq g =>
    exact g.reassign (fun i h => ⟨(eq _ h).2.1,(eq _ h).2.2.1⟩)

theorem Build.confined (u : Build r c ρ π p s P₀ A₀) : Confined A₀ c.zone := by
  induction u with
  | real e => exact e.confined
  | cut => exact confined_id _ _
  | merge _ _ _ a b => exact a.join b
  | raise _ _ e _ _ z v _ _ a => exact a.thenOp (isolated e z v)
  | adjust _ _ _ a => exact a

theorem Build.operator (u : Build r c ρ π p s P₀ A₀) : Spin A₀ := by
  induction u with
  | real e => exact e.operator
  | cut => exact fun x => ⟨x,fun _ => rfl⟩
  | merge _ _ _ a b => exact a.chain b
  | raise _ _ _ _ _ _ _ _ _ a => exact a.chain (lift_spin _ _ _ _)
  | adjust _ _ _ a => exact a

end Upper

end NR53.Wedge.Spin.Deferred
