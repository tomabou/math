import NR53.PendingDriver
import NR53.PendingTotal

/-! Rewrite the adaptive budget in the form used by W.6. Work counts one per command and a full pair of lengths per outer product, before multiplying by the incidence bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}
variable {S : Type}

def work (n p l m : ℕ) := l+(n+p)*m
def charge (n p s k l m : ℕ) := (k+1)*n*p+3*s*work n p l m

theorem one_scale (q : 0 ≤ δ) (v : 0 < s) : 1 ≤ scale δ s :=
  Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos v v)) q

theorem local_le (q : 0 ≤ δ) (v : 0 < s) (c : ℕ) :
    localFee s c ≤ (c+2:ℝ)*scale δ s*s := by
  have e : (1:ℝ) ≤ s := Nat.one_le_cast.mpr v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_scale q v)) (Nat.cast_nonneg s))
  unfold localFee
  push_cast
  linarith

theorem coarse (q : 0 ≤ δ) (v : 0 < s) (n p c k l m : ℕ) :
    total δ n p s c k l m ≤ (c+2:ℝ)*scale δ s*(charge n p s k l m:ℝ) := by
  have h := one_scale q v
  have w : ((n+p:ℕ):ℝ)*m ≤ (work n p l m:ℝ) := by
    unfold work;push_cast;exact le_add_of_nonneg_left (by positivity)
  have u : (m:ℝ)*slope δ n p s ≤
      (c+2:ℝ)*scale δ s*(2*s*(work n p l m:ℝ)) := by
    calc
      _ = (1:ℝ)*scale δ s*(2*s*(((n+p:ℕ):ℝ)*m)) := by unfold slope;ring
      _ ≤ _ := by gcongr;linarith
  have t := mul_le_mul_of_nonneg_left (local_le q v c)
    (by positivity : (0:ℝ) ≤ (work n p l m:ℝ))
  unfold total
  rw [show (l:ℝ)+((n+p:ℕ):ℝ)*m=(work n p l m:ℝ) by unfold work;push_cast;rfl]
  refine (add_le_add (add_le_add le_rfl u) t).trans_eq ?_
  unfold area charge
  push_cast;ring

/-! The bound only needs the padded area, a bound for the combined number of scalar and vector cells, and the last visited timestamp. No bound is imposed on the number of skipped timestamps. -/
section
variable {D : Driver F S} {x : Session F S}
variable {M N H r j₀ : ℕ}

theorem last_le {A : Mem (Action F)} (t : ∀ i < l, clock (A i) ≤ r) :
    last s A l ≤ r/s := by
  cases l with
  | zero => exact Nat.zero_le _
  | succ l => exact Nat.div_le_div_right ((Nat.sub_le _ _).trans (t l (Nat.lt_succ_self _)))

end

end

/-! A second clock for long jumps. Time advances only when another whole pivot is pushed. The interval of s positive ticks then contains at most s pushes in total. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {l : ℕ} {A₁ : Mem (Action F)} {b o : Bool}

/-! Sufficient order conditions for a complete trial. The two forests need only be laminar separately. For the serial clock, multiplicity and interval width follow automatically. -/
def Hierarchy (n p : ℕ) (A : Mem (Action F)) (l : ℕ) :=
  ∀ i < l, ∀ j < l, bulk (A i) = true → bulk (A j) = true →
    side (A i) = side (A j) → mode (A i) = mode (A j) →
    related (span n p (side (A i))) (mask (A i)) (mask (A j))

theorem Hierarchy.windows (a : Hierarchy n p A₁ l)
    (u : i ∈ records A₁ l s k b o) (v : j ∈ records A₁ l s k b o) :
    related (span n p b) (mask (A₁ i)) (mask (A₁ j)) := by
  obtain ⟨d,_,t,g,r⟩ := mem_records.mp u
  obtain ⟨e,_,f,x,y⟩ := mem_records.mp v
  rw [← g]
  exact a i d j e t f (g.trans x.symm) (r.trans y.symm)

theorem record_count_le :
    #(records A₁ l s k b o) ≤ adds A₁ l := by
  calc
    _ = ∑ i ∈ records A₁ l s k b o, unit (A₁ i) := by
      convert (sum_congr (s₁:=records A₁ l s k b o) rfl (fun i e =>
        show 1 = unit (A₁ i) by rw [unit,ite_eq_left (mem_records.mp e).2.2.1])) using 1
      simp
    _ ≤ adds A₁ l := sum_le_sum_of_subset (filter_subset _ _)

theorem common_schedule (q : Room n p s) (u : ∀ i < l, Legal n p (A₁ i))
    (a : Hierarchy n p A₁ l) (g : ∀ i < l, ∀ j < l, i ≤ j → clock (A₁ i) ≤ clock (A₁ j))
    (e : ∀ b o r, r < span n p b → ∀ t, #(stamps A₁ l b o r t) ≤ c)
    (d : adds A₁ l ≤ n) (f : adds A₁ l ≤ p) :
    Schedule n p s c A₁ l := by
  refine ⟨q,u,g,e,?_,fun _ _ _ _ v _ w => a.windows v w⟩
  intro k b o
  exact record_count_le.trans (by cases b;exact d;exact f)

end

end NR53.Windows.Pending
