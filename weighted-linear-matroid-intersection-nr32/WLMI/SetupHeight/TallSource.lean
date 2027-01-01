import WLMI.SetupHeight.TallTrace
import WLMI.FieldHeight.Conditions

/-!
# Substituting the square inputs into algebraic operand certificates

One denominator serves both compressed tables. Repeated references in an
expression can therefore use a power of this denominator, rather than
clearing distinct denominators along each path separately.
-/
noncomputable section
namespace WLMI.TallBits
open Height FieldHeight PivotBits History Tall Gauss
variable {S T : ℚ → Prop} {x y d : ℚ} {a b m e k r n : ℕ}

theorem subst_expr (h : Expression T a x) (hd : Expression S b d)
    (hs : ∀ x, T x → Expression S b (d*x)) :
    Expression S ((b+1)*a) (d^a*x) := by
  induction h with
  | zero => simpa using (Expression.zero (S:=S))
  | one => simpa using (Expression.one (S:=S))
  | input hv => rw [pow_one,mul_one]; exact (hs _ hv).pad
  | @pad m x _ ih =>
    rw [pow_succ',Nat.mul_succ,mul_assoc]
    exact (hd.mul ih).mono (by omega)
  | neg _ ih => rw [mul_neg]; exact ih.neg
  | @add m x y _ _ ih ij =>
    rw [pow_succ',Nat.mul_succ,mul_assoc,mul_add (d^m)]
    exact (hd.mul (ih.add ij)).mono (by omega)
  | @mul m n x y _ _ ih ij =>
    rw [pow_add,Nat.mul_add,mul_mul_mul_comm]
    exact ih.mul ij

theorem subst_fraction (h : Fraction T a x) (hs : Joint (syntaxGauge S) T b)
    (hk : (b+1)*a ≤ k) : Fraction S k x := by
  obtain ⟨d,hd,hd',ht⟩ := hs
  obtain ⟨q,hq,hq',hu⟩ := h
  refine ⟨d^a*q,mul_ne_zero (pow_ne_zero _ hd) hq,(subst_expr hq' hd' ht).mono hk,?_⟩
  rw [mul_assoc]
  exact (subst_expr hu hd' ht).mono hk

theorem subst_rule {i : Twin.Instruction} {v : V} (h : Rule T a i v)
    (hs : Joint (syntaxGauge S) T b) (hk : (b+1)*a ≤ k) : Rule S k i v := by
  cases i <;> simp only [Rule] at h ⊢ <;> try exact trivial
  case kmul => exact h.imp (fun q => subst_fraction q hs hk) (fun q => subst_fraction q hs hk)
  case kinv => exact subst_fraction h hs hk

variable (E : Rect ℚ (n+n) n a) (A B : Tab ℚ r n)

theorem summary_source :
    Joint (syntaxGauge (Source A B)) (Source (summary E A) (summary E B))
      (44*(1+r+n)^2) := by
  let s := 1+r+n
  have hp {X : Tab ℚ r n} (hx : Table (syntaxGauge (Source A B)) (Matrix.of X) 1) :
      Joint (syntaxGauge (Source A B)) (Cells (Matrix.of (summary E X))) (22*s^2) := by
    have hh := PivotBits.tall_prefix E hx (List.finRange (blocks r n))
    apply ((joint_cells _).mpr hh).mono
    exact size_estimate (s:=s) (r:=r) (n:=n) (b:=1) (by unfold s; omega) (by unfold s; omega)
  obtain ⟨ha,hb⟩ := source_tables A B
  apply ((hp ha).both (hp hb)).mono (a:=44*s^2) _ |>.sub
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact .inl (entries_of_mem hz)
    · exact .inr (entries_of_mem hz)
  · change 22*s^2+22*s^2+0 ≤ _
    omega

theorem summary_rule (hr : n ≤ r) {i : Twin.Instruction} {v : V}
    (h : Rule (Source (summary E A) (summary E B)) (m*(1+n+n)^e) i v) :
    Rule (Source A B) (45*m*(1+r+n)^(2+e)) i v := by
  apply subst_rule h (summary_source E A B)
  have hs : 1 ≤ (1+r+n)^2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ 45*(1+r+n)^2*(m*(1+r+n)^e) := by
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by rw [pow_add]; ring

end WLMI.TallBits
end
