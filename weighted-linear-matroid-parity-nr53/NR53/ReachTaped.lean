import NR53.ReachSilent

/-! The certificate attached to each positive node uses exactly its postorder slot. -/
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
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

section

inductive Taped (check : Check F I) (r : Bool) :
    ℕ → Structure I → (I → ℤ) → (I → ℤ) → (I → ℤ) → FamilyOut F I → Op → Prop
  | void {o : ℕ} {π p s : I → ℤ} : Taped check r o .void π p s (neutral F I) (LinearEquiv.refl _ _)
  | pair {o : ℕ} {i j : I} {π p s : I → ℤ} (ne : i ≠ j) (v : ∀ k ∈ ({j,i} : Set I), π k = p k)
      (odd : ∀ i, s i % 2 = 1) :
      Taped check r o (.pair j i) π p s (leaf F p s j {j,i}) (LinearEquiv.refl _ _)
  | merge {o : ℕ} {α β : Structure I} {π p s : I → ℤ} {P₀ P₁ : FamilyOut F I} {A₀ A₁ : Op}
      (u : Taped check r o α π p s P₀ A₀) (v : Taped check r (o+α.nodes) β π p s P₁ A₁)
      (e : Disjoint α.zone β.zone) :
      Taped check r o (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁)
  | raise {o : ℕ} {α : Structure I} {π p s : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op} {l : ℤ} {j : I} {v : I → F} {h : v j = 1}
      {A : Form F (I → F)}
      (child : Taped check r o α π p s P₀ A₀)
      (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
      (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
      (small : ∀ i ∉ α.zone, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p j < 2*l)
      (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone))
      (entry : check (o+α.nodes) α.zone π p s l j v (A₀.trans (liftAt A j v h))) :
      Taped check r o (.stretchBy l α) π (stretch p j l) s (installed P₀ p A j v)
        (A₀.trans (liftAt A j v h))
  | adjust {o : ℕ} {α : Structure I} {π p s π' q t : I → ℤ} {P₀ : FamilyOut F I} {A₀ : Op}
      (old : Taped check r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
      (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
      Taped check r o α π' q t P₀ A₀

omit [DecidableEq F] in
theorem Taped.built {check : Check F I} (e : Taped check r o α π p s P₀ A₀) :
    Built r α π p s P₀ A₀ := by
  induction e with
  | void => exact .void
  | pair d v a => exact .pair d v a
  | merge _ _ d h f => exact .merge h f d
  | raise _ a b c d e f g x _ y => exact .raise y a b c d e f g x
  | adjust _ t g y => exact .adjust y t g

end

/-! The leaves read by a derivation agree with the mask on each postorder subtree. -/
section

def Chose (Δ L : Set I) (A₀ : Op) (x : D) :=
  ∃ Z, Z.Nodup ∧ Exactly Δ L Z ∧ x = A₀ (term F Z.reverse)

omit [DecidableEq F] in
theorem Shifted.mask (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (e : Chose Δ α.zone A₀ x) : Exactly Δ α.zone Z := by
  obtain ⟨Y,n,m,h⟩ := e
  exact fun i => (c.selected n h).mem_iff.trans (m i)

omit [DecidableEq F] in
theorem Chose.child
    (e : Chose Δ L (A₀.trans (liftAt A j v h)) (single j v A x)) :
    Chose Δ L A₀ x := by
  obtain ⟨Z,n,m,w⟩ := e
  exact ⟨Z,n,m,(liftAt A j v h).injective w⟩

omit [DecidableEq F] in
theorem Chose.fork (e : Chose Δ (α.zone ∪ β.zone) (A₀.trans C₀) (x*y))
    (a : Built r α π p s P₀ A₀) (c : Built r β π p s Q₀ C₀)
    (d : Disjoint α.zone β.zone) (v : P₀ w b x z) (u : Q₀ w' b' y z') :
    Chose Δ α.zone A₀ x ∧ Chose Δ β.zone C₀ y := by
  obtain ⟨Z,n,m,h⟩ := e
  obtain ⟨X,f,_,_,ex⟩ := (a.reads _ _ _).mp ⟨z,v⟩
  obtain ⟨Y,g,_,_,ey⟩ := (c.reads _ _ _).mp ⟨z',u⟩
  have v₁ : (X++Y).Perm Z := by
    apply term_order (F:=F) ((Built.merge a c d).distinct (.both f g)) n
    apply (A₀.trans C₀).injective
    rw [read_merge a.confined c.confined d f g,← ex,← ey,h]
  have all (i) := (show i ∈ X ∨ i ∈ Y ↔ i ∈ X++Y from List.mem_append.symm).trans
    (v₁.mem_iff.trans (m i))
  refine ⟨⟨X,a.distinct f,?_,ex⟩,⟨Y,c.distinct g,?_,ey⟩⟩
  · intro i
    exact ⟨fun r => ⟨f.belongs i r,((all i).mp (.inl r)).2⟩,
      fun r => ((all i).mpr ⟨.inl r.1,r.2⟩).resolve_right
        (fun s => Set.disjoint_left.mp d r.1 (g.belongs i s))⟩
  · intro i
    exact ⟨fun r => ⟨g.belongs i r,((all i).mp (.inr r)).2⟩,
      fun r => ((all i).mpr ⟨.inr r.1,r.2⟩).resolve_left
        (fun s => Set.disjoint_left.mp d (f.belongs i s) r.1)⟩

end

end Spin

end NR53.Wedge
