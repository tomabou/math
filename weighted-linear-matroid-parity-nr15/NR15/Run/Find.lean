import NR15.Run.Union
import NR53.Digits
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}

namespace Forest
open Finset
variable {S : Finset ℕ} {d : Data} {r : Mem ℕ} {i j a b u v : ℕ}


def walkStep : Row (Data × ℕ) (Data × ℕ) := fun x y t =>
  parent x.1 x.2 ≠ x.2 ∧ y = (x.1,parent x.1 x.2) ∧ t = 1

def walkTest (x : Data × ℕ) := decide (parent x.1 x.2 ≠ x.2)

theorem search : Bill F (Stopped walkStep walkTest) := by
  refine Bill.stop (Bill.fit (fun x => (x.1,parent x.1 x.2)) ?_ ?_) ?_ ?_
  · circuit
  · intro x y t h; exact ⟨h.2.1.symm,h.2.2.ge⟩
  · circuit
  intro x y t h
  exact ⟨decide_eq_true h.1,h.2.2.ge⟩

theorem Good.path (g : Good S d r) {i : ℕ} (hi : i ∈ S) : ∃ l : ℕ,
    Walk walkStep (d,i) (d,r i) l l ∧ 2^l * size d i ≤ S.card := by
  by_cases e : r i = i
  · refine ⟨0,by rw [e,Nat.cast_zero]; exact .nil _,?_⟩
    simpa using g.bound _ hi
  obtain ⟨l,w,b⟩ := Good.path g (g.closed _ hi)
  have k : walkStep (d,i) (d,parent d i) 1 :=
    ⟨fun t => e ((g.atRoot _ hi).mp t),rfl,rfl⟩
  rw [g.flat i hi] at w
  refine ⟨l+1,by rw [Nat.cast_add,Nat.cast_one,add_comm (l:ℝ)]; exact .cons k w,?_⟩
  rw [pow_succ,mul_assoc]
  exact (Nat.mul_le_mul_left _ (g.ascend _ hi e)).trans b
termination_by S.card - size d i
decreasing_by
  have v := g.bound _ (g.closed _ hi)
  have t := g.ascend _ hi e
  have z := positive d i
  omega

def Lookup : Row ((Data × ℕ) × ℕ) ℕ := fun x j t =>
  ∃ (S : Finset ℕ) (r : Mem ℕ), Good S x.1.1 r ∧ x.1.2 ∈ S ∧
    j = r x.1.2 ∧ S.card ≤ x.2 ∧ (logFactor x.2 : ℝ) ≤ t

theorem paid_lookup : Bill F Lookup := by
  apply Bill.uniform
  intro I a b T q
  have u (i : I) : Stopped walkStep walkTest (a i) ((a i).1.1,b i) (2*T i) := by
    obtain ⟨S,r,g,h,e,cap,v⟩ := q i
    obtain ⟨l,w,y⟩ := g.path h
    have p : 2^l ≤ S.card :=
      (Nat.le_mul_of_pos_right _ (positive _ _)).trans y
    have m : l ≤ logFactor (a i).2 :=
      Nat.le_log_of_pow_le (by decide) (p.trans (by omega))
    have n : (1:ℝ) ≤ logFactor (a i).2 := by exact_mod_cast logFactor_pos _
    rw [e]
    exact ⟨_,_,w,(Nat.lt_two_pow_self).le.trans (p.trans cap),
      by simp [walkTest,(g.atRoot _ (g.root _ h)).mpr (g.fixed _ h)],
      by linarith [(Nat.cast_le (α:=ℝ)).mpr m]⟩
  exact (search.paid (a:=a) u).snd.grow 2 (by simp)

theorem paid_find {X : Type} {a : I → X}
    {S : I → Finset ℕ} {d : I → Data} {r : I → Mem ℕ} {i n : I → ℕ}
    {T : I → ℝ} (h : ∀ j, Good (S j) (d j) (r j)) (v : ∀ j, i j ∈ S j)
    (w : ∀ j, (S j).card ≤ n j) (l : ∀ j, (logFactor (n j):ℝ) ≤ T j)
    (pd : Paid F a d T) (pi : Paid F a i T) (pn : Paid F a n T) :
    Paid F a (fun j => r j (i j)) T :=
  ((pd.pair pi).pair pn).seq (paid_lookup.paid fun j => ⟨_,_,h j,v j,rfl,w j,l j⟩)


end Forest

end NR15.Run
