import NR53.DelayMakes
import NR53.DelayWire

/-! Branching enforces the bounds in the taken branch. A store overwrites exactly one generated entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

section
variable {a : I → X} {b : I → Y} {c : I → Z} {r : I → Mem R} {n m : I → ℕ}
namespace Makes

theorem store {f : I → Mem Y} {j : I → ℕ} (z : Makes F r a f n)
    (u : Paid F a j (fun i => (n i:ℝ))) (w : Makes F r a b n) (d : ∀ i, 1 ≤ n i) :
    Makes F r a (fun i => NR53.store (f i) (j i) (b i)) n := by
  obtain ⟨g,C,h⟩ := z
  obtain ⟨p,D,l⟩ := u.nat
  obtain ⟨v,E,e⟩ := w
  refine ⟨.store g p v,C+D+E+1,fun i => ?_⟩
  simp only [ReadRecipe.Fits,ReadRecipe.run,ReadRecipe.Safe,(h i).1,(e i).1,(l i).1,Nat.add_mul,Nat.one_mul]
  exact ⟨trivial,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h i).2.1 (l i).2) (e i).2.1) (d i),
    (h i).2.2.mono (by omega),(e i).2.2.mono (by omega)⟩

theorem choose {t : I → Bool} {d : I → Y} (hn : ∀ i, 1 ≤ n i)
    (test : Paid F a t (fun i => (n i:ℝ)))
    (yes : Makes F (fun i : {i // t i = true} => r i) (fun i => a i) (fun i => b i) (fun i => n i))
    (no : Makes F (fun i : {i // t i = false} => r i) (fun i => a i) (fun i => d i) (fun i => n i)) :
    Makes F r a (fun i => if t i then b i else d i) n := by
  obtain ⟨p,L,h⟩ := test.nat
  obtain ⟨v,C,l⟩ := yes
  obtain ⟨w,D,u⟩ := no
  refine ⟨.branch p v w,L+1+(C+D),fun i => ?_⟩
  have k := Nat.add_le_add (h i).2 (hn i)
  simp only [ReadRecipe.Fits,ReadRecipe.run,ReadRecipe.Safe,(h i).1,Nat.add_mul,Nat.one_mul]
  cases e : t i
  · have r₀ : (w.run (r i) (a i)).1 = d i ∧ w.Fits (r i) (D*n i) (a i) := u ⟨i,e⟩
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨r₀.1,Nat.add_le_add k (r₀.2.1.trans (Nat.le_add_left _ _)),r₀.2.2.mono (by omega)⟩
  · have r₀ : (v.run (r i) (a i)).1 = b i ∧ v.Fits (r i) (C*n i) (a i) := l ⟨i,e⟩
    simp only [ite_true]
    exact ⟨r₀.1,Nat.add_le_add k (r₀.2.1.trans (Nat.le_add_right _ _)),r₀.2.2.mono (by omega)⟩

theorem branch {t : I → Bool} {d : I → Y} (hn : ∀ i, 1 ≤ n i)
    (test : Paid F a t (fun i => (n i:ℝ))) (yes : Makes F r a b n) (no : Makes F r a d n) :
    Makes F r a (fun i => if t i then b i else d i) n :=
  choose hn test (yes.pull Subtype.val) (no.pull Subtype.val)

end Makes
end

/-! Copy and read costs are charged even for unused entries in a declared prefix. Reserves for local and already active readers multiply. -/
section

namespace Scope.Seal

def factor : {Y : Type} → Seal F Y → ℕ
  | _,.one _ => 0
  | _,.vec v => v.size+6
  | _,.pair a b => a.factor+b.factor

theorem linear (s : Seal F Y) (n : ℕ) : s.charge n ≤ s.factor*(n+1) := by
  induction s with
  | one => exact Nat.zero_le _
  | vec v => simp only [factor,charge];nlinarith [Nat.zero_le (v.size*n)]
  | pair a b ha hb =>
    rw [factor,charge,Nat.add_mul]
    exact Nat.add_le_add ha hb

end Scope.Seal

theorem copy_high (s : Scope.Seal F X) (n q K : ℕ) (h : q ≤ K) :
    s.bill (1+q) n + copyToll (1+q) n + 4 ≤ (s.factor+6)*(n+1)*(1+K) := by
  have l := (s.bill_le n (Nat.le_add_right 1 q)).trans (Nat.mul_le_mul (s.linear n)
    (Nat.add_le_add_left h 1))
  rw [Nat.add_mul s.factor,Nat.add_mul (_ * (n+1)) (6*(n+1))]
  have e : copyToll (1+q) n + 4 ≤ 6*(n+1)*(1+K) := by
    unfold copyToll
    nlinarith [Nat.mul_le_mul_left n h,Nat.zero_le (n*K)]
  rw [Nat.add_assoc]
  exact Nat.add_le_add l e

theorem inside_high (s : Scope.Seal F Y) (p : Code F X Y) (x : X)
    (n q k K : ℕ) (e : q ≤ K) :
    let t := (1+q)*(1+k)
    (p.metered t x).1 = (p.run x).1 ∧
    (p.metered t x).2+s.bill t n+4 ≤
      ((p.run x).2+s.factor*(n+1)+4)*(1+k)*(1+K) := by
  intro t
  have a : 1 ≤ t := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  obtain ⟨b,l⟩ := Scope.cost_bound p x a
  have w := (s.bill_le n a).trans (Nat.mul_le_mul_right t (s.linear n))
  refine ⟨b,?_⟩
  have d := Nat.add_le_add (Nat.add_le_add l w) (Nat.le_mul_of_pos_right 4 a)
  rw [← Nat.add_mul,← Nat.add_mul] at d
  rw [Nat.mul_assoc _ (1+k),Nat.mul_comm (1+k)]
  exact d.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left e _)))

end

end NR53
