import NR53.WideLabUpperExchange

/-! W.9. A physically permitted bottom word distinguishes a choice in a real subtree from the choice of partner at a virtual leaf. -/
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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}

inductive Select (ρ : I → I) : Upper I → List I → Prop
  | real {α : Structure I} {X : List I} (f : Pick α X) : Select ρ (.real α) X
  | empty {α : Structure I} {l : ℤ} : Select ρ (.cut l α) []
  | pair {α : Structure I} {l : ℤ} {i j : I} (d : j ∈ α.zone) (e : i ∈ α.zone)
      (n : i ≠ j) (m : ∀ k ∈ α.zone, ρ k = j) : Select ρ (.cut l α) [j,i]
  | both {c d : Upper I} {X Y : List I} (u : Select ρ c X) (v : Select ρ d Y) :
      Select ρ (.merge c d) (X++Y)
  | high {c : Upper I} {l : ℤ} {X : List I} (d : Select ρ c X) : Select ρ (.rise l c) X

theorem Select.belongs (m : Select ρ c X) : ∀ i ∈ X, i ∈ c.zone := by
  induction m with
  | real f => exact f.belongs
  | empty => simp
  | @pair α l i j d e _ _ => simp [zone,full,Structure.zone,d,e]
  | both _ _ a b => exact fun i h => (List.mem_append.mp h).imp (a i) (b i)
  | high _ a => exact a

theorem Select.central (m : Select ρ c X) (z : D) : z * term F X.reverse = term F X.reverse * z := by
  induction m with
  | real f => exact f.central z
  | empty => exact (mul_one _).trans (one_mul _).symm
  | pair => exact Pick.full.central z
  | both _ _ a b =>
    rw [List.reverse_append,show term F (_++_) = _ from word_append _ _ _,
      ← mul_assoc,b,mul_assoc,a,mul_assoc]
  | high _ a => exact a

/-! W.9. Each selected word contains each physical axis at most once and is unaffected by changes outside the current node. -/
theorem Select.retune (m : Select ρ c X) (v : ∀ i ∈ c.zone, ρ i = φ i) : Select φ c X := by
  induction m with
  | real f => exact .real f
  | empty => exact .empty
  | pair d e n u => exact .pair d e n (fun i h => (v i h).symm.trans (u i h))
  | both _ _ a b => exact .both (a (fun i h => v i (.inl h))) (b (fun i h => v i (.inr h)))
  | high _ a => exact .high (a v)

theorem Build.distinct (u : Build r c ρ π p s P₀ A₀) (f : Select ρ c X) : X.Nodup := by
  induction u generalizing X with
  | real e =>
    cases f with
    | real f => exact e.distinct f
  | cut =>
    cases f with
    | empty => simp
    | pair _ _ n _ => simp [Ne.symm n]
  | merge _ _ d a b =>
    cases f with
    | both h k =>
      exact List.nodup_append.mpr ⟨a h,b k,fun i v j z e =>
        Set.disjoint_left.mp d (h.belongs i v) (e.symm ▸ k.belongs j z)⟩
  | raise _ _ _ _ _ _ _ _ _ a =>
    cases f with
    | high h => exact a h
  | adjust _ _ e a =>
    exact a (f.retune (fun i h => (e i h).2.2.2.symm))

def Reads (c : Upper I) (ρ : I → I) (π s : I → ℤ) (P₀ : FamilyOut F I) (A₀ : Op) :=
  ∀ w b x, (∃ y, P₀ w b x y) ↔ ∃ Z, Select ρ c Z ∧
    weight π Z = w ∧ weight s Z = b ∧ x = A₀ (term F Z.reverse)

/-! W.9. At an identity leaf the chosen word is empty or exactly an ordered pin-partner pair. -/
theorem Reads.real (a : Built r α π p s P₀ A₀) :
    Reads (.real α) ρ π s P₀ A₀ := by
  intro w b x
  rw [a.reads]
  apply exists_congr
  intro Z
  refine and_congr ?_ Iff.rfl
  exact ⟨Select.real,fun f => by cases f;assumption⟩

theorem Reads.cut (u : j ∈ α.zone) (m : ∀ k ∈ α.zone, ρ k = j)
    (e : ∀ i ∈ α.zone, π i = p i) :
    Reads (.cut l α) ρ π s (leaf F p s j α.zone) (LinearEquiv.refl _ _) := by
  have t (i : I) : term F [j,i].reverse = basisElt F i * basisElt F j := by
    change basisElt F i * (basisElt F j * 1) = _
    rw [mul_one]
  have v (i) (r : i ∈ α.zone) : weight π [j,i] = p i+p j := by
    simp [weight,e _ r,e _ u,add_comm]
  have a (i) : weight s [j,i] = s i+s j := by simp [weight,add_comm]
  intro w b x
  constructor
  · rintro ⟨_,⟨rfl,rfl,rfl,_⟩|⟨i,g,n,rfl,rfl,rfl,_⟩⟩
    · exact ⟨_,.empty,rfl,rfl,rfl⟩
    exact ⟨_,.pair u g n m,v _ g,a _,(t _).symm⟩
  rintro ⟨Z,r,rfl,rfl,rfl⟩
  cases r with
  | empty => exact ⟨1,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  | pair d g n h =>
    obtain rfl := (m _ d).symm.trans (h _ d)
    exact ⟨_,.inr ⟨_,g,n,v _ g,a _,t _,rfl⟩⟩

/-! W.9. Concatenating the two child words is exact, including their exterior signs. -/
theorem read_merge (g : Confined A₀ c.zone) (u : Confined C₀ d₀.zone)
    (d : Disjoint c.zone d₀.zone) (a : Select ρ c X) (b : Select ρ d₀ Y) :
    (A₀.trans C₀) (term F (X++Y).reverse) =
      A₀ (term F X.reverse) * C₀ (term F Y.reverse) := by
  have h : OnAxes c.zone (term F X.reverse) :=
    term_in (fun i v => a.belongs i (List.mem_reverse.mp v))
  have v : OnAxes c.zoneᶜ (term F Y.reverse) :=
    term_in (fun i v => Set.disjoint_left.mp d.symm (b.belongs i (List.mem_reverse.mp v)))
  have m := (g.inside (Set.Subset.refl _) h).more
    (show c.zone ⊆ d₀.zoneᶜ from fun _ e => Set.disjoint_left.mp d e)
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
    g.remote.product v,← b.central,u.remote.product m]

theorem Reads.merge (ih : Reads c ρ π s P₀ A₀) (ik : Reads d₀ ρ π s P₁ A₁)
    (g : Confined A₀ c.zone) (h : Confined A₁ d₀.zone) (d : Disjoint c.zone d₀.zone) :
    Reads (.merge c d₀) ρ π s (combine P₀ P₁) (A₀.trans A₁) := by
  intro w b x
  constructor
  · rintro ⟨_,_,_,_,_,_,y₁,_,y₂,m,n,rfl,rfl,rfl,_⟩
    obtain ⟨X,u,rfl,rfl,rfl⟩ := (ih _ _ _).mp ⟨y₁,m⟩
    obtain ⟨Y,v,rfl,rfl,rfl⟩ := (ik _ _ _).mp ⟨y₂,n⟩
    exact ⟨_,.both u v,BlockStep.append_cost _ _ _,BlockStep.append_cost _ _ _,
      (read_merge g h d u v).symm⟩
  · rintro ⟨_,m,rfl,rfl,rfl⟩
    cases m with
    | @both _ _ X Y u v =>
      obtain ⟨y,m⟩ := (ih _ _ _).mpr ⟨X,u,rfl,rfl,rfl⟩
      obtain ⟨z,n⟩ := (ik _ _ _).mpr ⟨Y,v,rfl,rfl,rfl⟩
      exact ⟨y*z,_,_,_,_,_,_,_,_,m,n,BlockStep.append_cost _ _ _,BlockStep.append_cost _ _ _,
        read_merge g h d u v,rfl⟩

/-! W.9. The exposed words name exactly all full inputs of the current family, even if their leading term is zero. -/
theorem Reads.trans (ih : Reads c ρ π s P₀ A₀) (B : Op) (U : D →ₗ[F] D) :
    Reads c ρ π s (transfer P₀ B.toLinearMap U) (A₀.trans B) := by
  intro w b x
  constructor
  · rintro ⟨_,_,y,m,rfl,_⟩
    obtain ⟨X,h,e,f,rfl⟩ := (ih _ _ _).mp ⟨y,m⟩
    exact ⟨X,h,e,f,rfl⟩
  rintro ⟨X,u,e,f,rfl⟩
  obtain ⟨z,h⟩ := (ih _ _ _).mpr ⟨X,u,e,f,rfl⟩
  exact ⟨_,_,_,h,rfl,rfl⟩

theorem Reads.raise (ih : Reads c ρ π s P₀ A₀) :
    Reads (.rise l c) ρ π s (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  intro w b x
  rw [show installed P₀ p A j v =
    transfer P₀ (liftAt A j v h).toLinearMap (peak p A j v) from rfl,
    ih.trans (liftAt A j v h) _]
  apply exists_congr
  intro Z
  exact and_congr ⟨Select.high,fun f => by cases f;assumption⟩ Iff.rfl

/-! W.9. Prices, sides and the pin assignment on unrelated axes cannot alter these words. -/
theorem Reads.retune (a : Reads c ρ π s P₀ A₀)
    (v : ∀ i ∈ c.zone, π i = π' i ∧ s i = s' i ∧ ρ i = ρ' i) :
    Reads c ρ' π' s' P₀ A₀ := by
  intro w b x
  rw [a]
  apply exists_congr
  intro Z
  have g : Select ρ c Z ↔ Select ρ' c Z :=
    ⟨fun u => u.retune (fun i h => (v i h).2.2),fun u =>
      u.retune (fun i h => (v i h).2.2.symm)⟩
  rw [← g]
  refine and_congr_right ?_
  intro u
  rw [Rule.reweight Z π π' (fun i e => (v i (u.belongs _ e)).1),
    Rule.reweight Z s s' (fun i e => (v i (u.belongs _ e)).2.1)]

theorem Build.reads (a : Build r c ρ π p s P₀ A₀) : Reads c ρ π s P₀ A₀ := by
  induction a with
  | real g => exact .real g
  | cut _ d n e _ => exact .cut d n e
  | merge g h d u v => exact u.merge v g.confined h.confined d
  | raise _ _ _ _ _ _ _ _ _ a => exact a.raise
  | adjust _ _ e a => exact a.retune (fun i h => ⟨(e i h).1,(e i h).2.2⟩)

end Upper

end NR53.Wedge.Spin.Deferred
