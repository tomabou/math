import NR53.SwapRoot

/-! An ordered list of complete pairs chosen in a branch. Reverse order gives the literal exterior word including its sign. -/
set_option autoImplicit false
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

section

inductive Pick : Structure I → List I → Prop
  | void : Pick .void []
  | empty {j i : I} : Pick (.pair j i) []
  | full {j i : I} : Pick (.pair j i) [j,i]
  | both {α β : Structure I} {X Y : List I} (u : Pick α X) (v : Pick β Y) :
      Pick (.merge α β) (X++Y)
  | high {α : Structure I} {l : ℤ} {X : List I} (d : Pick α X) : Pick (.stretchBy l α) X

omit [Fintype I] [DecidableEq I] in
theorem Pick.belongs (m : Pick α X) : ∀ i ∈ X, i ∈ α.zone := by
  induction m with
  | void | empty => simp
  | full => simp [Structure.zone]
  | both _ _ a b => exact fun i h => (List.mem_append.mp h).imp (a i) (b i)
  | high _ a => exact a

omit [Fintype I] in
theorem Pick.central (m : Pick α X) (z : D) : z * term F X.reverse = term F X.reverse * z := by
  induction m with
  | void | empty => exact (mul_one _).trans (one_mul _).symm
  | @full j i =>
    have v : term F [j,i].reverse = basisElt F i * basisElt F j := by
      change basisElt F i * (basisElt F j * 1) = _
      rw [mul_one]
    rw [v]
    let s := fun _ : I => (1 : ℤ)
    exact ((Exposure.atom s s i).product (Exposure.atom s s j)).central
      (fun _ => rfl) (by decide) z
  | both _ _ a b =>
    rw [List.reverse_append,show term F (_++_) = _ from word_append _ _ _,
      ← mul_assoc,b,mul_assoc,a,mul_assoc]
  | high _ a => exact a

theorem Built.confined (m : Built r α π p s P₀ A₀) : Confined A₀ α.zone := by
  induction m with
  | void | pair => exact confined_id _ _
  | merge _ _ _ a b => exact a.join b
  | raise _ _ e _ _ z v _ _ a => exact a.thenOp (isolated e z v)
  | adjust _ _ _ a => exact a

end

/-! Evaluating the raw channels by plugging in the physical pair word, for arbitrary tree depth. -/
section

omit [Fintype I] in
theorem read_merge (g : Confined A₀ α.zone) (u : Confined C₀ β.zone)
    (d : Disjoint α.zone β.zone) (a : Pick α X) (b : Pick β Y) :
    (A₀.trans C₀) (term F (X++Y).reverse) =
      A₀ (term F X.reverse) * C₀ (term F Y.reverse) := by
  have h : OnAxes α.zone (term F X.reverse) :=
    term_in (fun i v => a.belongs i (List.mem_reverse.mp v))
  have v : OnAxes α.zoneᶜ (term F Y.reverse) :=
    term_in (fun i v => Set.disjoint_left.mp d.symm (b.belongs i (List.mem_reverse.mp v)))
  have m := (g.inside (Set.Subset.refl _) h).more
    (show α.zone ⊆ β.zoneᶜ from fun _ e => Set.disjoint_left.mp d e)
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
    g.remote.product v,← b.central,u.remote.product m]

def Reads (α : Structure I) (π s : I → ℤ) (P₀ : FamilyOut F I) (A₀ : Op) :=
  ∀ w b x, (∃ y, P₀ w b x y) ↔ ∃ Z, Pick α Z ∧
    weight π Z = w ∧ weight s Z = b ∧ x = A₀ (term F Z.reverse)

omit [Fintype I] in
theorem read_pair (n : i ≠ j) (d : ∀ k ∈ ({j,i} : Set I), π k = p k) :
    Reads (.pair j i) π s (leaf F p s j {j,i}) (LinearEquiv.refl F D) := by
  have t : term F [j,i].reverse = basisElt F i * basisElt F j := by
    change basisElt F i * (basisElt F j * 1) = _
    rw [mul_one]
  have e : weight π [j,i] = p i+p j := by
    simp [weight,d i (by simp),d j (by simp),add_comm]
  have f : weight s [j,i] = s i+s j := by simp [weight,add_comm]
  intro w b x
  constructor
  · rintro ⟨_,⟨rfl,rfl,rfl,_⟩|⟨u,g,l,rfl,rfl,rfl,_⟩⟩
    · exact ⟨_,.empty,rfl,rfl,rfl⟩
    · have : u = i := (Set.mem_insert_iff.mp g).resolve_left l
      subst u
      exact ⟨_,.full,e,f,t.symm⟩
  · rintro ⟨Z,a,rfl,rfl,rfl⟩
    cases a with
    | empty => exact ⟨1,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    | full => exact ⟨_,.inr ⟨_,by simp,n,e,f,t,rfl⟩⟩

end

/-! Physical supports for the two-graded raw coefficients. The representation also covers zero equality responses. -/
set_option maxHeartbeats 900000 in
theorem Built.reads (c : Built r α π p s P₀ A₀) : Reads α π s P₀ A₀ := by
  induction c with
  | void =>
    intro w b x
    constructor
    · rintro ⟨_,rfl,rfl,rfl,_⟩
      exact ⟨_,.void,rfl,rfl,rfl⟩
    · rintro ⟨_,m,rfl,rfl,rfl⟩
      cases m
      exact ⟨1,rfl,rfl,rfl,rfl⟩
  | pair n d _ => exact read_pair n d
  | @merge α β π p s P₀ P₁ A₀ A₁ g h d ih ik =>
    intro w b x
    constructor
    · rintro ⟨_,_,_,_,_,_,y₁,_,y₂,m,n,rfl,rfl,rfl,_⟩
      obtain ⟨X,u,rfl,rfl,rfl⟩ := (ih _ _ _).mp ⟨y₁,m⟩
      obtain ⟨Y,v,rfl,rfl,rfl⟩ := (ik _ _ _).mp ⟨y₂,n⟩
      exact ⟨_,.both u v,BlockStep.append_cost _ _ _,BlockStep.append_cost _ _ _,
        (read_merge g.confined h.confined d u v).symm⟩
    · rintro ⟨_,m,rfl,rfl,rfl⟩
      cases m with
      | @both _ _ X Y u v =>
        obtain ⟨y,m⟩ := (ih _ _ _).mpr ⟨X,u,rfl,rfl,rfl⟩
        obtain ⟨z,n⟩ := (ik _ _ _).mpr ⟨Y,v,rfl,rfl,rfl⟩
        exact ⟨y*z,_,_,_,_,_,_,_,_,m,n,BlockStep.append_cost _ _ _,BlockStep.append_cost _ _ _,
          read_merge g.confined h.confined d u v,rfl⟩
  | raise _ _ _ _ _ _ _ _ _ ih =>
    intro w b x
    constructor
    · rintro ⟨_,z,y,m,rfl,_⟩
      obtain ⟨X,h,e,f,rfl⟩ := (ih _ _ _).mp ⟨y,m⟩
      exact ⟨X,.high h,e,f,rfl⟩
    · rintro ⟨X,m,e,f,rfl⟩
      cases m with
      | high u =>
        obtain ⟨z,h⟩ := (ih _ _ _).mpr ⟨X,u,e,f,rfl⟩
        exact ⟨_,_,_,h,rfl,rfl⟩
  | @adjust α π p s π' q t _ _ _ _ d ih =>
    intro w b x
    rw [ih w b x]
    apply exists_congr
    intro Z
    apply and_congr_right
    intro u
    rw [Rule.reweight Z π π' (fun i e => (d i (u.belongs _ e)).1),
      Rule.reweight Z s t (fun i e => (d i (u.belongs _ e)).2.2)]

end Spin

end NR53.Wedge
