import NR15.Parity.Join

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Parity

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}

open NR15.Height
variable {c₁ c₂ : I → I} {f : (I → F) →ₗ[F] (I → F)}
variable {T U : List I}


/-- A change of basis does not mix classes, and only moves entries to cheaper axes. -/
def LocalMap (c : I → I) (p q : I → ℤ) (f : (I → F) →ₗ[F] (I → F)) :=
  ∀ i j, f (axis F i) j ≠ 0 → c j = c i ∧ q j ≤ p i

def LocalForm (c : I → I) (p : I → ℤ) (A : Form F (I → F)) :=
  ∀ i j, A.val (axis F i) (axis F j) ≠ 0 → c i = c j ∧ 0 ≤ p i + p j

theorem gen_step (b : LocalMap c₁ p q f) (i : I) :
    Span c₁ q (5*p i) [i] (gen F (f (axis F i))) := by
  have m (v : I → F) : gen F v = ∑ i, v i • basisElt F i := by
    have e : v = ∑ i, v i • axis F i := by
      ext i; exact (embed_at (f := id) Function.injective_id v i).symm
    conv => lhs; rw [e,map_sum]
    simp only [map_smul]
  rw [m]
  apply Span.sum;intro j _
  by_cases z : f (axis F i) j = 0
  · rw [z,zero_smul];exact .zero
  obtain ⟨d,e⟩ := b i j z
  apply Span.scale
  simpa only [term,word,mul_one,basisElt] using
    Span.single F ((Same.rfl c₁ []).pass d) (p:=q) (w:=5*p i) (by simp [weight];omega)

theorem push_word (b : LocalMap c₁ p q f) (X : List I) :
    Span c₁ q (5*weight p X) X (push f (term F X)) := by
  induction X with
  | nil =>
    change Span _ _ _ _ (push f 1);rw [map_one]
    exact Span.single F (Same.rfl c₁ []) (p:=q) (by simp [weight])
  | cons i X ih =>
    change Span _ _ _ _ (push f (gen _ (axis _ i) * term F X))
    rw [weight_cons,mul_add,map_mul,push_gen]
    exact (gen_step b i).join ih

theorem Span.send (h : Span c₁ p w T x) (b : LocalMap c₁ p q f) :
    Span c₁ q w T (push f x) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | add _ _ d e => rw [map_add];exact d.add e
  | scale r _ d => rw [map_smul];exact d.scale r
  | atom X _ e t => exact (push_word b X).raise t e

theorem remove_word (b : LocalForm c₁ p A) (i : I) (X : List I) :
    Span c₁ p (5*p i+5*weight p X) (i::X) (Wedge.cut (A.val (axis F i)) (term F X)) := by
  induction X with
  | nil => change Span _ _ _ _ (Wedge.cut _ (1:D));rw [cut_one];exact .zero
  | cons j X ih =>
    change Span _ _ _ _ (Wedge.cut _ (gen F (axis F j) * term F X))
    rw [cut_gen,weight_cons]
    apply Span.sub
    · by_cases z : A.val (axis F i) (axis F j) = 0
      · rw [z,zero_smul];exact .zero
      obtain ⟨d,e⟩ := b i j z
      exact (Span.single F (Same.drop d X) (by omega)).scale _
    · exact (ih.left j).raise (by omega) (Same.swap c₁ j i X)

theorem Span.remove (h : Span c₁ p w T x) (b : LocalForm c₁ p A) (i : I) :
    Span c₁ p (5*p i+w) (i::T) (Wedge.cut (A.val (axis F i)) x) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | add _ _ d e => rw [map_add];exact d.add e
  | scale r _ d => rw [map_smul];exact d.scale r
  | atom X _ e t => exact (remove_word b i X).raise (by omega) (e.pass rfl)

theorem inner_word (b : LocalForm c₁ p A) (X : List I) :
    Span c₁ p (5*weight p X) X (A.C (term F X)) := by
  induction X with
  | nil =>
    change Span _ _ _ _ (A.C 1);rw [A.one]
    exact Span.single F (Same.rfl c₁ []) (p:=p) le_rfl
  | cons i X ih =>
    change Span _ _ _ _ (A.C (gen F (axis F i) * term F X))
    rw [A.expand,weight_cons,mul_add]
    exact (ih.left i).add (ih.remove b i)

theorem Span.contract (h : Span c₁ p w T x) (b : LocalForm c₁ p A) :
    Span c₁ p w T (A.C x) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | add _ _ d e => rw [map_add];exact d.add e
  | scale r _ d => rw [map_smul];exact d.scale r
  | atom X _ e t => exact (inner_word b X).raise t e


end NR15.Parity
