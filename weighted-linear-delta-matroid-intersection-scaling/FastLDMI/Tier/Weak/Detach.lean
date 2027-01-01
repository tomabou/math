import FastLDMI.Tier.Weak.Fixed

/-! # Removing tests and reading their transformed rows by disjointness -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


theorem separated (σ : V → V) (a : Alt X) (v : Grouped (tag σ) (slide X)) :
    Blank σ X := by
  intro i h j
  by_cases d : i = j
  · rw [d]; exact a.diag _
  by_contra n
  have q : tag σ i = tag σ j := v (i:=inr i) (j:=inl j) n
  by_cases p : σ j = j <;> simp [tag,h,p,d] at q

theorem cancel (a : Rows P.mate F)
    (e : slide y.B * M = Polar.basis A * (slide (splice F + x.B) * L))
    (k : Stationary P.mate A) (v : IsUnit A.det) :
    slide (y.B - splice (F*A⁻¹)) * M =
      Polar.basis A * (slide x.B * L) := by
  have w : slide y.B * M =
      slide (splice (F*A⁻¹)) * (Polar.basis A * (slide x.B * L)) := by
    rw [e,←slide_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,basis_slide v,
      (k.inverse v).splice_act a]
    simp only [Matrix.mul_assoc]
  rw [sub_eq_neg_add,←slide_mul,Matrix.mul_assoc,w,←Matrix.mul_assoc,slide_mul,neg_add_cancel,
    slide_zero,Matrix.one_mul]

theorem remove_blank (v : Cache P Y All x L)
    (z : Cache P Y All y M) (w : Blank P.mate x.B)
    (a : Rows P.mate F)
    (e : slide y.B * M = Polar.basis A * (slide (splice F + x.B) * L))
    (k : Stationary P.mate A) (u : IsUnit A.det) :
    Blank P.mate (y.B - splice (F*A⁻¹)) := by
  refine separated _ (alt_sub (z.alt (Span.all V)) (splice_alt _)) ?_
  have t := cancel (x:=x) a e k u
  have r := k.tags.basis.mul ((w.tags (v.alt (Span.all V))).slide.mul (put_away v))
  rw [←t] at r
  have c := r.mul (put_away z).inverse
  rw [Matrix.mul_assoc,mul_nonsing_inv _ (unit z),Matrix.mul_one] at c
  exact c

theorem test_rows (v : Cache P Y All x L)
    (z : Cache P Y All y M) (w : Blank P.mate x.B)
    (a : Rows P.mate F)
    (e : slide y.B * M = Polar.basis A * (slide (splice F + x.B) * L))
    (k : Stationary P.mate A) (u : IsUnit A.det) (s : P.mate i = i) (j : V) :
    y.B i j = (F*A⁻¹) i j := by
  have c := remove_blank v z w a e k u i s j
  rw [Matrix.sub_apply,((k.inverse u).preserve a).at_single s] at c
  exact sub_eq_zero.mp c

end
end FastLDMI.Tier.Weak
