import NR15.Parity.Shade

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


theorem Span.raise (h : Span c₁ p w T x) (b : w ≤ u) (e : Same c₁ T U) :
    Span c₁ p u U x := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | atom X m d l => exact .atom X m (d.trans e) (l.trans b)

theorem Span.ascend (h : Span c₁ p w T x) (a : ∀ i j, c₁ i = c₁ j → c₂ i = c₂ j) :
    Span c₂ p w T x := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | atom X m d l => exact .atom X m (d.up a) l

theorem Span.left (h : Span c₁ p w T x) (i : I) :
    Span c₁ p (5*p i + w) (i::T) (basisElt F i * x) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ a b => rw [mul_add]; exact a.add b
  | scale c _ a => rw [mul_smul_comm]; exact a.scale c
  | atom X _ d l => exact single F (d.pass (i:=i) (j:=i) rfl) (by rw [weight_cons];omega)

theorem Span.join (h : Span c₁ p w T x) (b : Span c₁ p u U y) :
    Span c₁ p (w+u) (T++U) (x*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ a c => rw [add_mul]; exact a.add c
  | scale c _ a => rw [smul_mul_assoc]; exact a.scale c
  | atom X _ e t =>
    induction b with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ a c => rw [mul_add]; exact a.add c
    | scale c _ a => rw [mul_smul_comm]; exact a.scale c
    | atom Y _ g m =>
      rw [← word_append]
      apply single F (e.link g)
      have r : weight p (X ++ Y) = weight p X + weight p Y := by simp [weight]
      omega

theorem Span.sub (h : Span c₁ p w T x) (k : Span c₁ p w T y) :
    Span c₁ p w T (x-y) := by simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem Span.sum {K : Type} (r : Finset K) (y : K → D)
    (a : ∀ i ∈ r, Span c₁ p w T (y i)) : Span c₁ p w T (∑ i ∈ r, y i) := by
  classical
  induction r using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact .zero
  | insert i r e ih =>
    rw [Finset.sum_insert e]
    exact (a i (by simp)).add (ih (fun j h => a j (by simp [h])))


end NR15.Parity
