import NR53.FoldForest

/-! A shear in a pair fixes its volume element. This also holds for its price-filtered part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}

section

def hollow (F I : Type) [Field F] : Form F (I → F) := ⟨0,fun _ => rfl⟩

theorem exact_empty (z : A.val = 0) (p : I → ℤ) : (exactForm p A).val = 0 := by
  refine no_contacts (L:=Set.univ) (by simp) ?_
  intro i j _ _
  rw [exactForm,matrix_at]
  simp [tightMatrix,z]

theorem push_two (h : v k = 1) (u : k = i ∨ k = j) :
    push (rebase k v) (basisElt F i * basisElt F j) = basisElt F i * basisElt F j := by
  have g : rebase k v (axis F k) = axis F k := by
    rw [rebase_axis];simp [offset,h,axis]
  rw [basisElt,basisElt,map_mul,push_gen,push_gen]
  rcases u with rfl|rfl
  · rw [g,rebase_axis,map_add,map_smul,mul_add,mul_smul_comm,gen_self,smul_zero,add_zero]
  · rw [g,rebase_axis,map_add,map_smul,add_mul,smul_mul_assoc,gen_self,smul_zero,add_zero]

theorem focus_two (F : Type) [Field F] (u : k = i ∨ k = j) :
    focus k (basisElt F i * basisElt F j) = basisElt F i * basisElt F j := by
  simpa only [term,word,mul_one,basisElt,ite_eq_left u] using focus_pair (F:=F) k i j

theorem pair_actions (h : v k = 1) (u : k = i ∨ k = j)
    (z : A.val = 0) (p : I → ℤ) (g : x = 1 ∨ x = basisElt F i * basisElt F j) :
    single k v A x = x ∧ peak p A k v x = x := by
  change push _ (A.C x) = _ ∧ focus k (push _ ((exactForm p A).C x)) = _
  rw [empty_C z,empty_C (exact_empty z _)]
  rcases g with rfl|rfl
  · rw [map_one,map_one,focus_empty]; exact ⟨rfl,rfl⟩
  · rw [push_two h u,push_two (show atPrice p k v k = 1 by simp [atPrice,h]) u,focus_two F u]
    exact ⟨rfl,rfl⟩

omit [Fintype I] in
theorem leaf_two (g : leaf F π s j {j,i} w b' x y) :
    (x = 1 ∨ x = basisElt F i * basisElt F j) ∧ y = x := by
  rcases g with ⟨_,_,rfl,rfl⟩|⟨k,m,d,_,_,rfl,rfl⟩
  · exact ⟨.inl rfl,rfl⟩
  · have e : k = i := (show k = j ∨ k = i from m).resolve_left d
    exact ⟨.inr (by rw [e]),rfl⟩

theorem pair_fixed (h : v k = 1) (u : k = i ∨ k = j)
    (z : A.val = 0) (p π s : I → ℤ) :
    installed (leaf F π s j {j,i}) p A k v = leaf F π s j {j,i} := by
  funext w t x y
  apply propext
  constructor
  · rintro ⟨x,y,g,rfl,rfl⟩
    obtain ⟨b,q⟩ := leaf_two g
    subst y
    obtain ⟨a,d⟩ := pair_actions h u z p b
    change leaf F π s j {j,i} w t (single k v A x) (peak p A k v x)
    rwa [a,d]
  · intro g
    obtain ⟨b,q⟩ := leaf_two g
    subst y
    obtain ⟨a,d⟩ := pair_actions h u z p b
    exact ⟨_,_,g,a,d⟩

end

/-! On a two-axis set both choices of center span the same tight space. Only the sum of the two prices matters. -/
section

omit [Fintype I] in
theorem span_flip (F : Type) [Field F] (i j : I) :
    Submodule.span F (stars F i {i,j}) ≤ Submodule.span F (stars F j {j,i}) := by
  apply Submodule.span_le.mpr
  rintro x (rfl|⟨k,e,n,rfl⟩)
  · exact Submodule.subset_span (.inl rfl)
  have b : k = j := (show k = i ∨ k = j from e).resolve_left n
  subst k
  rw [basisElt,basisElt,gen_swap]
  exact Submodule.neg_mem _ (Submodule.subset_span (.inr ⟨i,by simp,n.symm,rfl⟩))

omit [Fintype I] in
theorem pair_realizes (F : Type) [Field F] (o : ∀ k, s k % 2 = 1)
    (g : p i+p j = π i+π j) (e : k = i ∨ k = j) :
    Realizes p s (leaf F π s j {j,i}) (stars F k {j,i}) := by
  rw [leaf_eq (q:=p) (fun x u h => by
    rw [(show x = j ∨ x = i from u).resolve_left h,g])]
  have a := leaf_exposed (F:=F) (j:=j) (L:={j,i}) (p:=p) o
  rcases e with rfl|rfl
  · refine ⟨a.empty,a.bound,?_⟩
    rw [a.span]
    exact (le_antisymm (span_flip F j k) (span_flip F k j)).trans
      (by rw [Set.pair_comm k])
  exact a

omit [Fintype I] in
theorem balanced (g : i ≠ j) (e : k = i ∨ k = j) (l : ℤ) (p : I → ℤ) :
    stretch p k l i+stretch p k l j = p i+p j := by
  rcases e with rfl|rfl <;> simp [stretch,g,g.symm]

theorem install_pair (o : ∀ k, s k % 2 = 1) (d : i ≠ j) (h : v k = 1)
    (g : p i+p j = π i+π j) (e : k = i ∨ k = j) :
    ∀ m : ℤ, 0 < m → Realizes (stretch p k m) s
      (installed (leaf F π s j {j,i}) p (hollow F I) k v) (stars F k {j,i}) := by
  intro m _
  rw [pair_fixed h e (show (hollow F I).val = 0 from rfl)]
  exact pair_realizes F o ((balanced d e m _).trans g) e

end

/-! Every inhabited clean subtree contains a full pair. In a two-element zone a genuine merge is impossible. -/
section

omit [Fintype I] [DecidableEq I] in
theorem pair_cases (g : k ∈ ({i,j} : Set I)) (h : m ∈ ({i,j} : Set I)) (e : k ≠ m) :
    (k = i ∧ m = j) ∨ (k = j ∧ m = i) := by
  rcases (show k = i ∨ k = j from g) with rfl|rfl <;>
    rcases (show m = _ ∨ m = _ from h) with rfl|rfl <;> tauto

omit [Fintype I] [DecidableEq I] in
theorem pair_fills (g : k ∈ ({i,j} : Set I)) (h : m ∈ ({i,j} : Set I)) (e : k ≠ m) :
    ({k,m} : Set I) = {i,j} := by
  rcases pair_cases g h e with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q]
  rw [p,q,Set.pair_comm]

theorem Ledger.two_points (g : Ledger xs α π p s P₀ A₀) (t : α.zone.Nonempty) :
    ∃ i j, i ∈ α.zone ∧ j ∈ α.zone ∧ i ≠ j := by
  induction g with
  | void => simp [Structure.zone] at t
  | @pair i j _ _ _ n => exact ⟨i,j,by simp [Structure.zone],by simp [Structure.zone],n⟩
  | merge _ _ _ u _ a _ =>
    obtain ⟨i,j,h,z,e⟩ := a u
    exact ⟨i,j,.inl h,.inl z,e⟩
  | raise _ _ _ _ _ _ _ _ _ a => exact a t
  | adjust _ _ _ a => exact a t

theorem Ledger.full_pair (g : Ledger xs α π p s P₀ A₀) (t : α.zone.Nonempty)
    (d : α.zone ⊆ ({i,j} : Set I)) : α.zone = {i,j} := by
  obtain ⟨k,m,b,c,e⟩ := g.two_points t
  refine Set.Subset.antisymm d ?_
  rw [← pair_fills (d b) (d c) e]
  exact Set.insert_subset b (Set.singleton_subset_iff.mpr c)

theorem Ledger.no_merge (g : Ledger xs α π p s P₀ A₀) (t : α.zone.Nonempty)
    (h : β.zone.Nonempty) (d : Disjoint α.zone β.zone)
    (z : (Structure.merge α β).zone = {i,j}) : False := by
  have e : α.zone = {i,j} := g.full_pair t (by rw [← z];exact Set.subset_union_left)
  obtain ⟨k,w⟩ := h
  exact Set.disjoint_left.mp d (show k ∈ α.zone by rw [e,← z];exact .inr w) w

theorem Ledger.pair_all (g : Ledger xs α π p s P₀ A₀) (z : α.zone = {i,j}) :
    (∀ x ∈ xs, x.domain = α.zone) ∧ (∀ k m, k ∈ α.zone → m ∈ α.zone → α.together k m) := by
  induction g with
  | void => simp [Structure.zone]
  | pair => exact ⟨by simp,fun _ _ a b => ⟨a,b⟩⟩
  | merge a _ d u v => exact (a.no_merge u v d z).elim
  | raise _ _ _ _ _ _ _ _ _ a =>
    exact ⟨fun x v => (List.mem_cons.mp v).elim (by rintro rfl; rfl) ((a z).1 x),fun _ _ a b => ⟨a,b⟩⟩
  | adjust _ _ _ a => exact a z

omit [Fintype I] [DecidableEq I] in
theorem Similar.peak_pair : Similar (.stretchBy l α) α :=
  ⟨rfl,fun _ _ a => Structure.member a,fun _ a => a,fun _ a => a⟩

omit [Fintype I] [DecidableEq I] in
theorem Similar.raise_pair (e : Similar (.pair i j) α) : Similar (.pair i j) (.stretchBy l α) := by
  refine ⟨e.zone,?_,fun _ a => e.flat a,fun _ a => e.edge a⟩
  simp only [Structure.together,e.zone,Structure.zone,imp_self,implies_true]

end

end Fold
end Spin

end NR53.Wedge
