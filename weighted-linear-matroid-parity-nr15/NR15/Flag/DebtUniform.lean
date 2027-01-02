import NR15.Flag.Debt
/-! An optimal whole-interval bill yields a single count and a
per-position toll. These control all subintervals at arbitrary
coefficients, even when each call uses different dimensions. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D a b i j k l m n o p r s t u v w : ℕ}
    {X : Rule} {q f g : Mem ℕ}


def Dominates (X : Rule) (o n : ℕ) (c : ℕ) (q : Mem ℕ) :=
  ∀ i j, o ≤ i → i+j ≤ o+n → ∀ a b, value X a b i j ≤ c*a + b*use i j q

theorem agree (e : ∀ t, o ≤ t → t < o+n → f t = g t) : use o n f = use o n g := by
  exact sum_congr rfl fun i h => e _ (Nat.le_add_right ..) (Nat.add_lt_add_left (mem_range.mp h) _)

def splice (k : ℕ) (f g : Mem ℕ) : Mem ℕ := fun i => if i < k then f i else g i

theorem use_left (e : i+j ≤ k) : use i j (splice k f g) = use i j f :=
  agree fun _ _ m => ite_eq_left (m.trans_le e)

theorem use_right (e : k ≤ i) : use i j (splice k f g) = use i j g :=
  agree fun _ h _ => ite_eq_right (not_lt.mpr (e.trans h))

theorem use_splice (o l m : ℕ) (f g : Mem ℕ) :
    use o (l+m) (splice (o+l) f g) = use o l f + use (o+l) m g := by
  rw [concatenated,use_left le_rfl,use_right le_rfl]

theorem Dominates.app (x : Dominates X o l a f) (y : Dominates X (o+l) m b g) :
    Dominates X o (l+m) (a+b) (splice (o+l) f g) := by
  intro i j h u A B
  rw [add_mul]
  by_cases w : i+j ≤ o+l
  · rw [use_left w]
    exact (x i j h w A B).trans (by omega)
  by_cases z : o+l ≤ i
  · rw [use_right z]
    exact (y i j z (by omega) A B).trans (by omega)
  let t := o+l-i
  have e : i+t = o+l := by unfold t;omega
  have k : j = t + (j-t) := by omega
  have d := x i t h e.le A B
  have s := y (o+l) (j-t) le_rfl (by omega) A B
  conv_rhs => rw [k,concatenated,e,use_left e.le,use_right le_rfl,mul_add]
  conv_lhs => rw [k]
  have v := combine X A B i t (j-t)
  rw [e] at v
  omega

theorem Bound.uniform (u : Bound X A B o n k) :
    ∃ c q, c*A + B*use o n q ≤ k ∧ Dominates X o n c q := by
  induction u with
  | nil o =>
    refine ⟨0,fun _ => 0,by simp [use],?_⟩
    intro i j h t a b
    simp [show j=0 by omega]
  | single o =>
    refine ⟨1,fun _ => 0,by simp [use],?_⟩
    intro i j h t a b
    have l : j ≤ 1 := by omega
    exact (ceiling ..).trans ((Nat.mul_le_mul_right a l).trans (Nat.le_add_right ..))
  | @run o n q u =>
    refine ⟨1,q,by rw [one_mul],?_⟩
    intro i j h t a b
    rw [one_mul]
    exact (Bound.run (u.part h t)).ge
  | @app o l m p r _ _ s t =>
    obtain ⟨c,f,v,x⟩ := s
    obtain ⟨e,g,w,y⟩ := t
    refine ⟨_,_,?_,x.app y⟩
    rw [use_splice,add_mul,mul_add]
    omega

end NR15.Flag.Debt

