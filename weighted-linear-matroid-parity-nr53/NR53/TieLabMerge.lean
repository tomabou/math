import NR53.TieLabCompatible

/-! Include both empty-child cases in the structural merge. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Fold.ByOwner
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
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
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

theorem combineHere (m : Ledger xs α π p s P₀ A₀) (n : Ledger ys β π p s P₁ A₁)
    (e : Disjoint α.zone β.zone) :
    Holds (ys++xs) (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁) := by
  by_cases a : α.zone.Nonempty
  · by_cases b : β.zone.Nonempty
    · exact ⟨_,_,.merge m n e a b,.refl,fun _ _ => Iff.rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := n.absent b
    rw [List.nil_append,neutral_last]
    exact ⟨_,_,m,.left,fun _ _ => Iff.rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := m.absent a
  rw [List.append_nil,neutral_first]
  exact ⟨_,_,n,.right,fun _ _ => Iff.rfl⟩

theorem Holds.merge (m : Holds xs α π p s P₀ A₀) (n : Holds ys β π p s P₁ A₁)
    (e : Disjoint α.zone β.zone) :
    Holds (ys++xs) (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁) := by
  obtain ⟨γ,Q₀,g,d,a⟩ := m
  obtain ⟨δ,Q₁,h,f,b⟩ := n
  rw [← d.zone,← f.zone] at e
  obtain ⟨ζ,R₀,k,r,c⟩ := combineHere g h e
  exact ⟨_,_,k,(d.both f).trans r,fun w x => (c w x).trans (a.combine b w x)⟩

theorem Holds.adjust (m : Holds xs α π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
    Holds xs α π' q t P₀ A₀ := by
  obtain ⟨β,Q₀,g,d,a⟩ := m
  rw [← d.zone] at eq
  exact ⟨_,_,.adjust g odd eq,d,a⟩

/-! Compute the existing fold while retaining the complete top partition. -/
section
variable {κ : Archive F I}

theorem forest (m : Kept κ.Known r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1) :
    ∃ xs, xs.length = α.nodes ∧ Under α.zone xs ∧ Read κ o xs ∧
      Holds (fold xs) α π p s P₀ A₀ := by
  induction m with
  | void => exact ⟨[],rfl,by simp [Under],trivial,_,_,.void,.refl,fun _ _ => Iff.rfl⟩
  | pair d u a =>
    exact ⟨[],rfl,by simp [Under],trivial,_,_,.pair d u a,.refl,fun _ _ => Iff.rfl⟩
  | merge _ _ e u v =>
    obtain ⟨xs,h,a,b,c⟩ := u odd
    obtain ⟨ys,h',a',b',c'⟩ := v odd
    refine ⟨ys++xs,by simp [h,h',Structure.nodes,add_comm],?_,?_,?_⟩
    · intro r y
      rcases List.mem_append.mp y with g|g
      · exact ⟨(a' _ g).1,(a' _ g).2.trans Set.subset_union_right⟩
      exact ⟨(a _ g).1,(a _ g).2.trans Set.subset_union_left⟩
    · rw [read_append,h]
      exact ⟨b',b⟩
    · rw [side_by_side a' a e.symm]
      exact c.merge c' e
  | @raise o α π p s P₀ A₀ l j v h A child pos held allow legal off cross small _ all entry u =>
    obtain ⟨xs,n,d,b,c⟩ := u odd
    refine ⟨⟨α.zone,j,p j,l,v⟩::xs,by simp only [List.length_cons,n,Structure.nodes],?_,?_,?_⟩
    · intro a z
      rcases List.mem_cons.mp z with rfl|t
      · exact ⟨held,Set.Subset.refl _⟩
      exact d _ t
    · rw [Read,n]
      exact ⟨has_iff.mpr entry,b⟩
    exact c.next odd pos held allow legal off cross small all
  | adjust _ a b u =>
    obtain ⟨xs,n,d,e,c⟩ := u a
    exact ⟨xs,n,d,e,c.adjust a b⟩

end

/-! A two-coordinate interval collapses to a pair, with both indices still in the same owner. -/
theorem tiny_pair (g : Ledger xs α π p s P₀ A₀) (t : Tiny α.zone)
    (o : ∀ i, s i % 2 = 1) :
    ∃ β, Compatible α β ∧
      Ledger (broad xs) β (posted xs π) p s P₀ (LinearEquiv.refl _ _) := by
  obtain ⟨i,j,v⟩ := t
  obtain ⟨a,b,n,u,y⟩ := g.one_leaf v
  have e : α.zone = {a,b} := u.zone.symm
  have l := (g.pair_all e).1
  have r := (g.increments l).1
  have z := only_two (show Tiny α.zone from ⟨a,b,e⟩) l
  have A : a ∈ α.zone := by rw [e];simp
  have B : b ∈ α.zone := by rw [e];simp
  have k : p b + p a = π b + π a := by
    have h := balanced_shift n (xs:=xs) (by rw [Set.pair_comm,← e];exact g.under)
    rw [r _ A,r _ B]
    omega
  have m : P₀ = leaf F p s a {a,b} := y.trans (leaf_eq (by
    intro c q h
    have d : c = b := (show c = a ∨ c = b from q).resolve_left h
    exact d.symm ▸ k.symm))
  rw [z.2,m]
  have z₀ : Compatible α (.pair a b) := by
    refine ⟨u,?_⟩
    intro i j g
    have t := Structure.member g
    rw [e] at t
    exact t
  refine ⟨_,z₀,.pair n ?_ o⟩
  intro c w
  rw [posted,z.1,change_same l (e.symm ▸ w)]
  exact (r _ (e.symm ▸ w)).symm

end NR53.Wedge.Spin.Fold.ByOwner
