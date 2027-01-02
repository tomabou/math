import NR15.Flag.DebtCharge
import NR15.Shear.Short
/-! A physical price certificate, parallel to the ordinary-copy
certificate. Translating a whole interval leaves the cost unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D i j k l m n o p r s t u v w : ℕ}
variable {X Y Z : Rule} {q : ℕ → ℕ}
variable {F : Type} [Field F] [DecidableEq F] {x : Shear.Chart F}
    {f g : Mem (ℤ × ℤ)} {a b d : ℤ}

def meets (f : Mem (ℤ × ℤ)) (d : ℤ) (i : ℕ) :=
  (f i).1 ≤ d ∧ d ≤ (f i).2

def overlap (f : Mem (ℤ × ℤ)) (o n : ℕ) (d : ℤ) :=
  ∑ i ∈ range n, if meets f d (o+i) then 1 else 0

def rays (f : Mem (ℤ × ℤ)) : Rule :=
  fun o n q => ∀ d : ℤ, overlap f o n d ≤ 7 + 8 * use o n q

theorem translated (h : ∀ t < n,
      (f (o+t)).1 + a = (g (p+t)).1 ∧ (f (o+t)).2 + a = (g (p+t)).2) :
    Map (rays f) (rays g) o p n := by
  intro s l m q r e u d
  have y : overlap g (p+s) l d = overlap f (o+s) l (d-a) := by
    unfold overlap
    apply sum_congr rfl
    intro i k
    obtain ⟨x,y⟩ := h (s+i) (by have := mem_range.mp k;omega)
    rw [add_assoc,add_assoc]
    have b : meets g d (p+(s+i)) ↔ meets f (d-a) (o+(s+i)) := by
      unfold meets
      omega
    simp only [b]
  have b : use (o+s) l q = use (p+s) l r :=
    sum_congr rfl (fun i t => e i (mem_range.mp t))
  rw [y,← b]
  exact u _

theorem overlap_add (f : Mem (ℤ × ℤ)) (o n m : ℕ) (d : ℤ) :
    overlap f o (n+m) d = overlap f o n d + overlap f (o+n) m d := by
  unfold overlap
  rw [sum_range_add]
  simp only [add_assoc]

theorem Bound.shear (h : Bound (rays f) A B o n k) :
    ∃ u v, A*u + B*v ≤ 8*k ∧ ∀ d, overlap f o n d ≤ u+v := by
  induction h with
  | nil o => exact ⟨0,0,by simp,fun _ => by simp [overlap]⟩
  | single o =>
    refine ⟨1,0,by simp;omega,fun _ => ?_⟩
    simp only [overlap,range_one,sum_singleton]
    split <;> decide
  | @run o n q h =>
    refine ⟨7,8*use o n q,?_,h _ _ le_rfl le_rfl⟩
    rw [mul_left_comm B]
    omega
  | @app o l m i j _ _ g h =>
    obtain ⟨a,b,s,e⟩ := g
    obtain ⟨c,d,r,v⟩ := h
    refine ⟨a+c,b+d,?_,fun q => ?_⟩
    · rw [mul_add,mul_add B];omega
    rw [overlap_add]
    have := e q
    have := v q
    omega

theorem load_at (x : Shear.Chart F) (d : ℤ) :
    #(Shear.load x d) = overlap (Shear.bands x) 0 (Shear.len x) d := by
  simp [Shear.load,Windows.group,Shear.hit,overlap,meets]

end NR15.Flag.Debt

