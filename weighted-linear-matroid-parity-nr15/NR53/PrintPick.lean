import NR53.PrintSample

/-! Factor an unordered family into the distinguished child and the rest, retaining the exact physical output rather than a projective equivalence. -/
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
variable {Dₐ Dᵦ : Matrix I I F} {d₀ d₁ : I → I → F}

def Parallel (P₀ Q₀ : FamilyOut F I) := ∀ w x, Raw P₀ w x ↔ Raw Q₀ w x

omit [Fintype I] in
theorem select_child {U : Type} {G : U → FamilyOut F I} {r : U} {S : Set U}
    (o : ∀ i, s i % 2 = 1) (d : Realizes p s (G r) D₀)
    (m : Join G S w b x y) (e : r ∈ S) :
    Raw (combine (G r) (Join G (S \ {r}))) w x := by
  induction m with
  | empty =>
    exact ⟨_,_,_,_,_,_,_,_,_,_,d.empty,.empty _,(zero_add _).symm,rfl,(one_mul _).symm,rfl⟩
  | @take S i u c w b x y z t a f g h =>
    by_cases p : i = r
    · subst i
      exact ⟨_,_,_,_,_,_,_,_,_,_,f,g,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,v,w',rfl,_,rfl,_⟩ := h ⟨e,Ne.symm p⟩
    have l := (d.bound v).1.central o (d.bound v).2 x
    have b₀ : Join G (S \ {r}) _ _ _ _ :=
      Join.take ⟨a,p⟩ f (w'.weaken (fun _ q => ⟨⟨q.1.1,q.2⟩,q.1.2⟩))
    exact ⟨_,_,_,_,_,_,_,_,_,_,v,b₀,by omega,rfl,by rw [← mul_assoc,l,mul_assoc],rfl⟩

omit [Fintype I] in
theorem parallel_child {U : Type} {G : U → FamilyOut F I} {r : U} {S : Set U}
    (o : ∀ i, s i % 2 = 1) (d : Realizes p s (G r) D₀) (e : r ∈ S) :
    Parallel (combine (G r) (Join G (S \ {r}))) (Join G S) := by
  intro w x
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,v,u,rfl,_,rfl,_⟩
    exact ⟨_,_,.take e v u⟩
  · rintro ⟨_,_,h⟩
    exact select_child o d h e

omit [Fintype I] [DecidableEq I] in
theorem Parallel.combine (a : Parallel P₀ Q₀) (b : Parallel P₁ Q₁) :
    Parallel (Spin.combine P₀ P₁) (Spin.combine Q₀ Q₁) := by
  intro w x
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,v,u,rfl,_,rfl,_⟩
    obtain ⟨_,_,f⟩ := (a _ _).mp ⟨_,_,v⟩
    obtain ⟨_,_,g⟩ := (b _ _).mp ⟨_,_,u⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,f,g,rfl,rfl,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,v,u,rfl,_,rfl,_⟩
    obtain ⟨_,_,f⟩ := (a _ _).mpr ⟨_,_,v⟩
    obtain ⟨_,_,g⟩ := (b _ _).mpr ⟨_,_,u⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,f,g,rfl,rfl,rfl,rfl⟩
end Spin

end NR53.Wedge
