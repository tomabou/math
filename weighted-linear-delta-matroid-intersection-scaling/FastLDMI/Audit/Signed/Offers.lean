import FastLDMI.TS2.Select.Charge

/-!
# Natural scores before clipping

The slots passed to a recursive weighted call satisfy
`TS2.Projection.Limit`. The cap for distinct successful supports
does not automatically cover failing or padded offers. The
unconditional pre-clipping bound below covers them as well, including
the partial sums in the paid traversal.
-/

open LDMI Finset
namespace FastLDMI.Audit.Signed
open Global.Finder TS2 TS2.Recursive

variable {m n N : ℕ} {w : Fin m → ℕ} {s : Slots (Fin m)}

def partialScore (d : Finset (Fin m)) (w : Fin m → ℕ) (L : List (Fin m)) :=
  Pulse.roll L (fun i => do
    let b ← Pulse.bit d i
    Pulse.test b (fun _ => Pulse.read w i) (fun _ => Pulse.ref 0)) 0 Pulse.plus

theorem partial_score (d : Finset (Fin m)) (w : Fin m → ℕ) (l t : List (Fin m)) :
    (partialScore d w t).val ≤ (partialScore d w (l++t)).val := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => exact ih.trans (Nat.le_add_left _ _)

theorem score_before_clip (a : Axis (Fin m)) (h : Projection.Limit s w N) (D : Finset (Labels m)) :
    (TS2.Select.amount a w D).val ≤ m*N ∧ (TS2.Select.amount a w D).time ≤ 8+a.len*26 ∧
    ∀ l t, a.indices = l++t →
      (partialScore (TS2.Oracle.extract D) w t).val ≤ (TS2.Select.amount a w D).val := by
  refine ⟨?_,TS2.Select.amount_time a w D,?_⟩
  · rw [TS2.Select.amount_val,Compress.score]
    have le : (TS2.Oracle.extract D).card ≤ m := by
      simpa using card_le_univ (TS2.Oracle.extract D)
    refine (sum_le_sum (g:=fun _ => N) (fun i _ => h.single i)).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right N le
  intro l t eq
  have z := partial_score (TS2.Oracle.extract D) w l t
  rw [← eq] at z
  apply z.trans
  change (Pulse.sumOn a (TS2.Oracle.extract D) (Pulse.read w)).val ≤ _
  rw [Pulse.sumOn_val,TS2.Select.amount_val]
  exact le_rfl

theorem charge_offer (a : Axis (Fin m)) (o : Axis (Fin n)) (h : Projection.Limit s w N)
    (Q : Fin n → Finset (Labels m)) :
    (TS2.Select.charge a o w Q N).time ≤ 4+n*(22+m*26) ∧
      ∀ i, (TS2.Select.amount a w (Q i)).val ≤ m*N ∧
        (TS2.Select.charge a o w Q N).val i ≤ N := by
  refine ⟨TS2.Select.charge_time a o w Q N,fun i =>
    ⟨(score_before_clip a h (Q i)).1,?_⟩⟩
  rw [TS2.Select.charge_val]
  exact min_le_right _ _

end FastLDMI.Audit.Signed
