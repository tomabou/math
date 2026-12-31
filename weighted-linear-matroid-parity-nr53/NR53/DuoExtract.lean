import NR53.DuoMatrix
import NR53.DuoRegion

/-! A product is characterized by its action on scalars and on a generator at the left of any exterior word. -/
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
variable {R S : Four F}

structure Acts (i j : I) (R : Four F) (B : Ext F (I → F) ≃ₗ[F] Ext F (I → F)) : Prop where
  number : ∀ a : F, B (algebraMap F D a) = algebraMap F D a
  onGen : ∀ v : I → F, ∀ x : D, B (gen F v * x) = gen F (operate i j R v) * B x

theorem Acts.unique (e : Acts i j R A₀) (f : Acts i j R A₁) : A₀ = A₁ := by
  apply LinearEquiv.ext
  intro x
  induction x using Wedge.induction with
  | scalar => rw [e.number,f.number]
  | add _ _ u v => rw [map_add,map_add,u,v]
  | left _ _ v => rw [e.onGen,f.onGen,v]

theorem Acts.identity (F : Type) [Field F] (i j : I) :
    Acts i j (eye F) (LinearEquiv.refl _ _) := by
  refine ⟨fun _ => rfl,fun v x => ?_⟩
  have g : operate i j (eye F) v = v := by
    ext k
    by_cases e : k = i
    · simp [operate,eye,e]
    by_cases d : k = j
    · simp [operate,eye,← d,e]
    simp [operate,d,e]
  rw [g];rfl

theorem Acts.follow (g : Acts i j R A₀) (z : A.val = 0) (h : v k = 1)
    (u : ∀ x, rebase k v (operate i j R x) = operate i j S x) :
    Acts i j S (A₀.trans (liftAt A k v h)) := by
  have a (x : D) : (A₀.trans (liftAt A k v h)) x = push (rebase k v) (A₀ x) := by
    change push _ (A.C _) = _
    rw [empty_C z]
    rfl
  constructor
  · intro c
    rw [a,g.number,AlgHom.commutes]
  intro v₀ x
  rw [a,g.onGen,map_mul,push_gen,u,a]

def nextTwo (i j : I) (a : Slip F I) (R : Four F) :=
  if a.center = i then upper (a.values j) R else lower (a.values i) R

def matrixTwo (i j : I) : List (Slip F I) → Four F
  | [] => eye F
  | a::xs => nextTwo i j a (matrixTwo i j xs)

theorem matrix_det (i j : I) (xs : List (Slip F I)) :
    detTwo (matrixTwo i j xs) = 1 := by
  induction xs with
  | nil => simp [matrixTwo,detTwo,eye]
  | cons a xs ih =>
    rw [matrixTwo,nextTwo]
    split
    · rw [det_upper,ih]
    · rw [det_lower,ih]

theorem Acts.step (g : Acts i j R A₀) (z : A.val = 0) (h : v k = 1)
    (e : i ≠ j) (d : k = i ∨ k = j) (u : ∀ k ∉ ({i,j} : Set I), v k = 0) (r l : ℤ) :
    Acts i j (nextTwo i j ⟨{i,j},k,r,l,v⟩ R) (A₀.trans (liftAt A k v h)) := by
  apply g.follow z
  rcases d with rfl|rfl
  · simp only [nextTwo,↓reduceIte]
    exact fun _ => operate_left e h u _ _
  · simp only [nextTwo,ite_eq_right e.symm]
    exact fun _ => operate_right e h u _ _

/-! Read a binary part as a two-by-two product, retaining the original orientation of the pair. -/
section
variable {a₀ b₀ : I}

theorem Ledger.acts (g : Ledger xs α π p s P₀ A₀) (e : i ≠ j) (z : α.zone = {i,j}) :
    Acts i j (matrixTwo i j xs) A₀ := by
  induction g with
  | void | pair => exact Acts.identity _ _ _
  | merge a _ d u v => exact (a.no_merge u v d z).elim
  | @raise xs α π p s P₀ A₀ l k v h A child pos held allow legal off cross small all x =>
    have t : α.zone = {i,j} := z
    have a := no_contacts off (fun k m b c => cross _ _ ((child.pair_all t).2 k m b c))
    rw [matrixTwo,t]
    rw [t] at held small
    exact (x t).step a h e held small _ _
  | adjust _ _ _ x => exact x z

omit [Fintype I] in
theorem exchange_leaf (e : ∀ k ∈ ({j,i} : Set I), π k = π' k ∧ s k = t k) :
    leaf F π s j {j,i} = leaf F π' t j {j,i} := by
  funext w b x y
  obtain ⟨e₀,u₀⟩ := e j (by simp)
  unfold leaf
  simp only [e₀,u₀]
  apply propext
  refine or_congr Iff.rfl ?_
  refine exists_congr fun k => ?_
  by_cases z : k ∈ ({j,i} : Set I)
  · rw [(e k z).1,(e k z).2]
  simp [z]

theorem Ledger.one_leaf (g : Ledger xs α π p s P₀ A₀) (z : α.zone = {i,j}) :
    ∃ a₀ b₀, b₀ ≠ a₀ ∧ Similar α (.pair a₀ b₀) ∧ P₀ = leaf F π s a₀ {a₀,b₀} := by
  induction g with
  | void =>
    have b : i ∈ (Structure.void : Structure I).zone := by rw [z];simp
    exact False.elim b
  | @pair a b π p s n u o =>
    exact ⟨b,a,n,.refl,exchange_leaf (fun i v => ⟨(u i v).symm,rfl⟩)⟩
  | merge a _ d u v => exact (a.no_merge u v d z).elim
  | @raise xs α π p s P₀ A₀ l k v h A child pos held allow legal off cross small all x =>
    have t : α.zone = {i,j} := z
    have a := no_contacts off (fun k m b c => cross _ _ ((child.pair_all t).2 k m b c))
    obtain ⟨a₀,b₀,d,q,rfl⟩ := x t
    have b : k ∈ ({a₀,b₀} : Set I) := (show α.zone = {a₀,b₀} from q.zone.symm) ▸ held
    exact ⟨_,_,d,Similar.peak_pair.trans q,pair_fixed h
      (Or.symm (show k = a₀ ∨ k = b₀ from b)) a p π s⟩
  | adjust _ _ u x =>
    obtain ⟨a₀,b₀,d,q,rfl⟩ := x z
    rw [← q.zone] at u
    exact ⟨_,_,d,q,exchange_leaf (fun i v => ⟨(u i v).1,(u i v).2.2⟩)⟩

end

end Fold
end Spin

end NR53.Wedge
