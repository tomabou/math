import WLMI.FieldHeight.Conditions
import WLMI.FieldHeight.Extension
import WLMI.Extension.AllTapes

/-! # Uniform expression certificates for the three alphabets -/
noncomputable section
namespace WLMI.FieldHeight
open Height WLMI.Uniform WLMI.Flag Scalar
variable {r n l b d : ℕ} {S : ℚ → Prop} {A B : Tab ℚ r n} {w : Wt n}
    {x : Input ℚ r n}

theorem binary (S : ℚ → Prop) (l : ℕ) :
    Letters (syntaxGauge S) (letter (radix ℚ l)) (2*l) := by
  refine ⟨1,one_ne_zero,Expression.one.mono (Nat.zero_le _),fun v => ?_⟩
  rw [one_mul,radix_read]
  exact of_binary l _ (numeral_lt v)

theorem masked (hA : Table (syntaxGauge S) (Matrix.of x.1) b)
    (hB : Table (syntaxGauge S) (Matrix.of x.2.1) b) (z : Coins r n) (l : ℕ) :
    Letters (syntaxGauge S) (letter (randomWord l x z)) (l*(b+b+(r*n+r*n)+1)+l) := by
  have hm : Letters (syntaxGauge S) (readAll x) (b+b) := by
    obtain ⟨e,he,he',hv⟩ :=
      ((PivotBits.joint_cells _).mpr hA).both ((PivotBits.joint_cells _).mpr hB)
    refine ⟨e,he,he',fun i => hv _ ?_⟩
    unfold readAll Half.join
    cases finSumFinEquiv.symm i with
    | inl j => exact .inl ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
    | inr j => exact .inr ⟨(finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2,rfl⟩
  unfold randomWord nudge
  split
  · obtain ⟨e,he,he',hv⟩ := binary S l
    have hl : 2*l ≤ l*(b+b+(r*n+r*n)+1)+l := by rw [Nat.mul_succ]; omega
    exact ⟨e,he,(syntaxGauge S).mono hl he',fun i => (syntaxGauge S).mono hl (hv i)⟩
  · obtain ⟨e,he,he',hv⟩ := hm.subsetPowers z l
    have hl : l*(b+b+(r*n+r*n)+(syntaxGauge S).loss)+(syntaxGauge S).loss+l ≤
        l*(b+b+(r*n+r*n)+1)+l := by simp only [syntaxGauge,add_zero,Nat.mul_succ]; omega
    exact ⟨e,he,(syntaxGauge S).mono hl he',fun i => (syntaxGauge S).mono hl (hv i)⟩

theorem masked_actual (z : Coins r n) (l : ℕ) :
    Letters (syntaxGauge (Source A B))
      (letter (((randomCode l).program.run ((A,B,w),z)).1))
      (l*(1+1+(r*n+r*n)+1)+l) := by
  rw [((randomCode l).spec ((A,B,w),z)).1]
  exact masked (x:=(A,B,w)) (source_tables A B).1 (source_tables A B).2 z l

variable {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E] [NeZero d]

theorem lift_table {I J : Type} {M : Matrix I J ℚ}
    (g : Generator ℚ E c) (h : Table (syntaxGauge S) M b) :
    Table (arrayGauge S g) (M.map (inclusion g.b)) b := by
  obtain ⟨e,he,hs,hh⟩ := h
  refine ⟨inclusion g.b e,(map_ne_zero_iff _ (inclusion g.b).injective).mpr he,
    source_lift g hs,fun i j => ?_⟩
  rw [Matrix.map_apply,← map_mul]
  exact source_lift g (hh i j)

end WLMI.FieldHeight
