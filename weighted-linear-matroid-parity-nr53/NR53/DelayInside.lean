import NR53.DelayTolls

/-! Execute an existing program on a local generated array and copy the answer. The extra charge is applied to the metered reads of this execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

variable {a : I → X} {b : I → Y} {c : I → Z} {Q P : I → ℕ} {T U : I → ℝ}
namespace Paced

theorem internal_estimate {n u C L H t : ℕ} {w : ℝ} (e : (n:ℝ)+1 ≤ w)
    (l : (t:ℝ) ≤ C*w) :
    (((t+H*(n+1)+4)*(1+L*u):ℕ):ℝ) ≤
      (↑((C+H+4)*(1+L)):ℝ)*(w*(1+u)) := by
  have b : 1 ≤ w := (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans e
  have k : (0:ℝ) ≤ w := zero_le_one.trans b
  push_cast
  rw [mul_mul_mul_comm ((C:ℝ)+H+4)]
  apply mul_le_mul
  · linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) H)]
  · nlinarith [Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) L]
  · positivity
  positivity

theorem inside (s : Scope.Seal F Z) (a : I → X) {n u : I → ℕ} {v : I → Mem Y}
    (l : ∀ i, (n i:ℝ)+1 ≤ T i)
    (sizes : Paid F a (fun i => (n i,u i)) T)
    (m : Makes F (fun _ : I × ℕ => fun _ => ()) (fun i => (a i.1,i.2))
      (fun i => v i.1 i.2) (fun i => u i.1))
    (h : Paid F (fun i => (a i,v i)) c T) (Q : I → ℕ) :
    Paced F a (fun i => s.copy (n i) (c i)) (fun i => T i*(1+u i)) Q := by
  obtain ⟨p,C,d⟩ := h
  obtain ⟨g,L,k⟩ := m
  have b : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (l i)
  have z := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have t := sizes.thenFixed (z.fst.pair ((Fixed.num L).times z.snd)) b
  let r := fun i => (a i,n i,L*u i)
  have f : Paid F a r T := Paid.input.pair t
  refine ((f.mono (fun i => le_mul_of_one_le_right (zero_le_one.trans (b i)) (by simp))).paced Q).seq ?_
  refine ⟨.inside g s p,(C+s.factor+4)*(1+L),0,fun i q K e _ => ?_⟩
  have v₁ : (fun j : ℕ => (g.run (fun _ => ()) (a i,j)).1) = v i :=
    funext (fun j => (k (i,j)).1)
  obtain ⟨a₁,a₂⟩ := inside_high s p (a i,v i) (n i) q (L*u i) K e
  simp only [MeteredAt,Flow.run,localTable,r,v₁,a₁,(d i).1]
  refine ⟨trivial,fun j => (k (i,j)).2,e,?_⟩
  apply ((Nat.cast_le (α:=ℝ)).mpr a₂).trans
  rw [Nat.cast_mul,Nat.cast_add 1 K,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (internal_estimate (L:=L) (H:=s.factor) (u:=u i) (l i) (d i).2)
    (by positivity)

end Paced

end NR53
