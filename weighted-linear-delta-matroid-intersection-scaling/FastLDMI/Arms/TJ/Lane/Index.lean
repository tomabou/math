import FastLDMI.Arms.TJ.Group.Scheme

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Lane

variable {A I K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] [Field K]
    {a b : A} {i j k : I} {J : A → Board I K} {R : I → I → K}
    {ρ : I → K} {t w : Finset I}

abbrev Idx (A I : Type) := A ⊕ₗ I
abbrev src (a : A) : Idx A I := toLex (inl a)
abbrev pos (i : I) : Idx A I := toLex (inr i)

theorem cases {P : Idx A I → Prop}
    (u : ∀ a, P (src a)) (v : ∀ i, P (pos i)) (x : Idx A I) : P x := by
  obtain ⟨x,rfl⟩ := toLex.surjective x
  cases x with
  | inl a => exact u a
  | inr i => exact v i

@[simp] theorem src_eq : src (I:=I) a = src b ↔ a = b := by simp [src]
@[simp] theorem pos_eq : pos (A:=A) i = pos j ↔ i = j := by simp [pos]
@[simp] theorem src_ne : src a ≠ pos i := by simp [src,pos]
@[simp] theorem pos_ne : pos i ≠ src a := (src_ne (i:=i) (a:=a)).symm

@[simp] theorem src_lt : src (I:=I) a < src b ↔ a < b := Sum.Lex.inl_lt_inl_iff
@[simp] theorem pos_lt : pos (A:=A) i < pos j ↔ i < j := Sum.Lex.inr_lt_inr_iff
@[simp] theorem src_first : src a < pos i := Sum.Lex.inl_lt_inr _ _

def split (f : A → K) (g : I → K) (x : Idx A I) := Sum.elim f g (ofLex x)

@[simp] theorem split_src (f : A → K) (g : I → K) : split f g (src a) = f a := rfl
@[simp] theorem split_pos (f : A → K) (g : I → K) : split f g (pos i) = g i := rfl

theorem sum_split (f : Idx A I → K) :
    ∑ x, f x = (∑ a, f (src a)) + ∑ i, f (pos i) := by
  rw [← toLex.sum_comp f,Fintype.sum_sum_type]

theorem dot_split (x y : Idx A I → K) :
    x ⬝ᵥ y = (∑ a, x (src a)*y (src a)) + ∑ i, x (pos i)*y (pos i) :=
  sum_split (fun i => x i * y i)

end Lane

end
end FastLDMI.Arms.TJ
