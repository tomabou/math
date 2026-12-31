import NR53.DelayTolls

/-! Install a permanent read-only table from a copied backing. The factor used by the machine is a fixed program literal times a computed size, justified on all indices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

variable {a : I → X} {b : I → Y} {c : I → Z} {Q P : I → ℕ} {T U : I → ℝ}
abbrev SourceTable (X R : Type) := (X × Mem R) × R × ℕ × ℕ
def backed (L : ℕ) (x : SourceTable X R) : Backing X R :=
  (x.1,x.2.1,x.2.2.1,L*x.2.2.2)

theorem fix_backed (L : ℕ) : Fixed F (backed (X:=X) (R:=R) L) := by
  have y := Fixed.var (F:=F) (X:=SourceTable X R)
  exact y.fst.pair (y.snd.fst.pair (y.snd.snd.fst.pair ((Fixed.num L).times y.snd.snd.snd)))

theorem Paced.install (s : Scope.Seal F X) (a : I → SourceTable X R) {b : I → Mem Y}
    (g : Makes F (fun j : I × ℕ => borrow (a j.1))
      (fun j => (s.copy (a j.1).2.2.1 (a j.1).1.1,j.2)) (fun j => b j.1 j.2)
      (fun j => (a j.1).2.2.2))
    (l : ∀ i, ((a i).2.2.1:ℝ)+1 ≤ T i) (w : ∀ i, (a i).2.2.2 ≤ Q i) :
    Paced F a b T Q := by
  obtain ⟨p,L,h⟩ := g
  have v : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (l i)
  refine (((fix_backed (X:=X) (R:=R) L).paid a v).paced Q).seq ?_
  refine ⟨.install s p,s.factor+6,L,fun i q K e r => ?_⟩
  have u := copy_high s (a i).2.2.1 q K e
  refine ⟨funext (fun j => (h (i,j)).1),fun j => (h (i,j)).2,
    max_le e ((Nat.mul_le_mul_left L (w i)).trans r),?_⟩
  apply ((Nat.cast_le (α:=ℝ)).mpr u).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add (a i).2.2.1,Nat.cast_add 1 K,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (l i) (Nat.cast_nonneg _))
    (by positivity)

end NR53
