import NR15.Tier.RvDock
import NR53.InitLabPeriodStripPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

structure Menu (n : ℕ) where
  pair : Fin n → Fin n → Prop
  cut : Fin n → ℤ → Spin.Structure (Fin n) → Prop

variable {m : Menu n}

inductive Matches (m : Menu n) (root : Fin n → Fin n) : Upper (Fin n) → Prop where
  | empty : Matches m root (.real .void)
  | pair {i j : Fin n} : m.pair j i → root j = j → part root j = {j,i} →
    Matches m root (.real (.pair j i))
  | cut {l : ℤ} {a : Spin.Structure (Fin n)} {j : Fin n} :
    m.cut j l a → j ∈ a.zone → part root j = a.zone → Matches m root (.cut l a)
  | merge {a b : Upper (Fin n)} : Matches m root a → Matches m root b →
    Matches m root (.merge a b)
  | rise {a : Upper (Fin n)} {l : ℤ} : Matches m root a → Matches m root (.rise l a)

def Serves (m : Menu n) (root : Fin n → Fin n) (X : Set (Fin n)) : Prop :=
  ∀ j ∈ X, root j = j →
    (∃ i, i ≠ j ∧ part root j = {j,i} ∧ m.pair j i) ∨
    (∃ l a, 0 < l ∧ part root j = a.zone ∧ m.cut j l a)

def Ledger (m : Menu n) (root a : Fin n → Fin n) (π p s : Fin n → ℤ) (L : Set (Fin n))
    (P : FamilyOut F (Fin n)) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F)
    (b₀ b₁ : Replace.Packet F) :=
  Prefix b₀ b₁ ∧ ∃ (α : Upper (Fin n)) (Q : FamilyOut F (Fin n))
      (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)),
    b₀.1 + α.nodes = b₁.1 ∧ α.zone = L ∧ Matches m root α ∧
    (∀ i j, α.full.together i j → a i = a j) ∧
    (∀ i ∈ L, ∀ j ∈ L, a i = a j → α.full.together i j) ∧
    (∀ w, Prefix b₁ w → Upper.Kept (Branched.orderTag n w).Known false b₀.1 α root π p s Q A₀) ∧
    Parallel Q P ∧ Samples L A₀ u A

namespace Ledger

theorem change (g : Ledger m root a π p s L P A u b₀ b₁)
    (r : ∀ i ∈ L, ∀ j ∈ L, A i j = B i j) :
    Ledger m root a π p s L P B u b₀ b₁ := by
  obtain ⟨l,α,Q,A₀,d,e,h,m,f,j,t,x⟩ := g
  refine ⟨l,α,Q,A₀,d,e,h,m,f,j,t,x.axis_at,?_⟩
  intro i b j c
  rw [← r _ b _ c,x.pair_at _ b _ c]

theorem parallel (g : Ledger m root a π p s L P A u b₀ b₁) (e : Parallel P Q) :
    Ledger m root a π p s L Q A u b₀ b₁ := by
  obtain ⟨l,α,U,A₀,d,n,h,m,f,j,t,x⟩ := g
  exact ⟨l,α,U,A₀,d,n,h,m,f,j,fun w x => (t w x).trans (e w x),x⟩

theorem merge (g : Ledger m root a π p s L P A u b₀ b₁)
    (r : Ledger m root a π p s G Q A u b₁ b₂) (e : Disjoint L G)
    (away : ∀ i ∈ L, ∀ j ∈ G, a i ≠ a j)
    (f : ∀ i ∈ L, ∀ j ∈ G, A i j = 0) (k : ∀ i ∈ G, ∀ j ∈ L, A i j = 0) :
    Ledger m root a π p s (L ∪ G) (Spin.combine P Q) A u b₀ b₂ := by
  obtain ⟨l,α,U,A₀,d,rfl,h,m,m₀,j,t,x⟩ := g
  obtain ⟨l',β,V',A₁,d',rfl,h',m',m₁,j',t',x'⟩ := r
  refine ⟨l.trans l',.merge α β,_,A₀.trans A₁,?_,rfl,.merge h h',?_,?_,?_,t.combine t',?_⟩
  · rw [Upper.nodes,← Nat.add_assoc,d,d']
  · intro i j v
    exact Or.elim v (m i j) (m' i j)
  · rintro i (g|g) j (b|b) eq
    · exact Or.inl (m₀ _ g _ b eq)
    · exact (away _ g _ b eq).elim
    · exact (away _ b _ g eq.symm).elim
    · exact Or.inr (m₁ _ g _ b eq)
  · intro w v
    exact .merge (j _ (l'.trans v)) (d.symm ▸ j' _ v) e
  · exact x.join x' (j b₁ (.refl _)).taped.built.confined
      (j' b₂ (.refl _)).taped.built.confined e f k

theorem blank : Ledger m root a π p s ∅ (Join T ∅) A u b₀ b₀ := by
  refine ⟨.refl _,.real .void,neutral F (Fin n),LinearEquiv.refl _ _,rfl,rfl,.empty,
    fun _ _ t => False.elim t,fun _ t => False.elim t,fun _ _ => .real .void,?_,
    Samples.flat (by simp) (by simp)⟩
  intro w x
  constructor
  · rintro ⟨_,_,rfl,_,rfl,_⟩
    exact ⟨_,_,.empty _⟩
  · rintro ⟨_,_,g⟩
    cases g with
    | empty => exact ⟨0,1,rfl,rfl,rfl,rfl⟩
    | take m => exact False.elim m

theorem next (o : ∀ i, s i % 2 = 1) (l : j ∈ S)
    (v : Realizes p s (T j) (stars F j (part a j)))
    (g : Ledger m root a π p s (part a j) (T j) A u b₀ b₁)
    (r : Ledger m root a π p s (a ⁻¹' (S \ {j})) (Join T (S \ {j})) (blocked a A) u b₁ b₂) :
    Ledger m root a π p s (a ⁻¹' S) (Join T S) (blocked a A) u b₀ b₂ := by
  have h : Ledger m root a π p s (part a j) (T j) (blocked a A) u b₀ b₁ := by
    apply g.change
    intro i m k d
    exact (ite_eq_left (show a i = a k from Eq.trans m (Eq.symm d))).symm
  have w (i) (m : i ∈ part a j) (k) (u : k ∈ a ⁻¹' (S \ {j})) : a i ≠ a k :=
    fun t => u.2 (t.symm.trans m)
  have d : Disjoint (part a j) (a ⁻¹' (S \ {j})) :=
    Set.disjoint_left.mpr (fun _ f g => w _ f _ g rfl)
  have e : a ⁻¹' S = part a j ∪ a ⁻¹' (S \ {j}) := by
    ext i
    change a i ∈ S ↔ a i = j ∨ a i ∈ S ∧ a i ≠ j
    by_cases t : a i = j <;> simp [t,l]
  rw [e]
  exact (h.merge r d w (fun _ m _ t => ite_eq_right (w _ m _ t))
    (fun _ m _ t => ite_eq_right (w _ t _ m).symm)).parallel (parallel_child (G:=T) o v l)


end Ledger
end Release
end NR53.Repair.Actual.Middle.Veil
