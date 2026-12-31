import NR53.DelayAudit
import NR53.DelayMakes

/-! A reusable upper bound for a single uniform program. K is only a proof bound on the running reserve. Neither K nor the family index is passed to the program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53
variable {F R X Y Z S : Type} [Field F] [DecidableEq F] {I J : Type*}

def MeteredAt (e : Episode Y) (y : Y) (T : ℝ) (K : ℕ) :=
  e.val = y ∧ e.valid ∧ e.extra ≤ K ∧ (e.ticks:ℝ) ≤ T*(1+K)

def Paced (F : Type) [Field F] [DecidableEq F] (a : I → X) (b : I → Y)
    (T : I → ℝ) (Q : I → ℕ) :=
  ∃ (p : Flow F X Y) (C D : ℕ), ∀ i (q K : ℕ), q ≤ K → D*Q i ≤ K →
    MeteredAt (p.run q (a i)) (b i) (C*T i) K

variable {a : I → X} {b : I → Y} {c : I → Z} {Q P : I → ℕ} {T U : I → ℝ}

theorem Paid.paced (h : Paid F a b T) (Q : I → ℕ) : Paced F a b T Q := by
  obtain ⟨p,C,t⟩ := h
  refine ⟨.core p,C,0,fun i q K e _ => ?_⟩
  obtain ⟨r,l,v⟩ := Flow.core_trace p (a i)
  rw [v]
  refine ⟨(t i).1,trivial,e,?_⟩
  change (((p.run (a i)).2+r*q:ℕ):ℝ) ≤ _
  have y : (p.run (a i)).2+r*q ≤ (p.run (a i)).2*(1+K) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add_left (Nat.mul_le_mul l e) _
  exact (Nat.cast_le (α:=ℝ)).mpr y |>.trans (by
    push_cast
    exact mul_le_mul_of_nonneg_right (t i).2 (by positivity))

namespace Paced

theorem input : Paced F a a T Q := Paid.input.paced _

theorem pull (h : Paced F a b T Q) (f : J → I) :
    Paced F (fun j => a (f j)) (fun j => b (f j)) (fun j => T (f j)) (fun j => Q (f j)) := by
  obtain ⟨p,C,D,l⟩ := h
  exact ⟨p,C,D,fun j => l (f j)⟩

theorem congr (h : Paced F a b T Q) {d : I → Y} (e : ∀ i, b i = d i) : Paced F a d T Q := by
  rw [← funext e];exact h

theorem grow (h : Paced F a b T Q) (k : ℕ) (l : ∀ i, T i ≤ k*U i) : Paced F a b U Q := by
  obtain ⟨p,C,D,t⟩ := h
  refine ⟨p,C*k,D,fun i q K e r => ?_⟩
  obtain ⟨w,v,u,b⟩ := t i q K e r
  refine ⟨w,v,u,b.trans ?_⟩
  rw [Nat.cast_mul,mul_assoc (C:ℝ) k]
  gcongr
  exact l i

theorem mono (h : Paced F a b T Q) (l : ∀ i, T i ≤ U i) : Paced F a b U Q :=
  h.grow 1 (by simpa using l)

theorem cap (h : Paced F a b T Q) (l : ∀ i, Q i ≤ P i) : Paced F a b T P := by
  obtain ⟨p,C,D,t⟩ := h
  exact ⟨p,C,D,fun i q K e r => t i q K e ((Nat.mul_le_mul_left _ (l i)).trans r)⟩

theorem result (h : Paced F a b T Q) :
    ∃ (p : Flow F X Y) (C D : ℕ), ∀ i, ∃! z : Y × ℕ,
      p.Returns (a i) z.1 z.2 ∧ z.1 = b i ∧ (z.2:ℝ) ≤ C*T i*(1+(D:ℝ)*Q i) := by
  obtain ⟨p,C,D,t⟩ := h
  refine ⟨p,C,D,fun i => ?_⟩
  obtain ⟨e,v,_,u⟩ := t i 0 (D*Q i) (Nat.zero_le _) le_rfl
  rw [Nat.cast_mul] at u
  exact ⟨((p.run 0 (a i)).val,(p.run 0 (a i)).ticks),⟨⟨v,rfl,rfl⟩,e,u⟩,fun _ h =>
    Prod.ext h.1.2.1.symm h.1.2.2.symm⟩

end Paced

end NR53
