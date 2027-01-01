import FastLDMI.Adapt.Step

/-!
# Ordered fan and price actions

The time parameter is the number of steps already taken. Repeated
hubs use the updated row and price at every occurrence.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

variable {B D : Type}
variable {l : Fin (early k) → B} {r₁ : Fin (late k) → B}

def trace (act : B → D → D) (w : Fin k → B) (x : D) : ℕ → D
  | 0 => x
  | t+1 => if h : t < k then act (w ⟨t,h⟩) (trace act w x t) else trace act w x t

theorem trace_step (act : B → D → D) (w : Fin k → B) (x : D) (t : Fin k) :
    trace act w x (t.val+1) = act (w t) (trace act w x t.val) := by
  rw [trace,dif_pos t.isLt]

theorem trace_early (act : B → D → D) (l : Fin (early k) → B)
    (r₁ : Fin (late k) → B) (x : D) (y : m ≤ early k) :
    trace act (merge (k:=k) l r₁) x m = trace act l x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := early_late k
    have z : m < k := by omega
    rw [trace,dif_pos z,show (⟨m,z⟩ : Fin k) = before k ⟨m,y⟩ from rfl,
      merge_before,ih (by omega),trace.eq_2 act l x m,dif_pos (show m < early k from y)]

theorem trace_late (act : B → D → D) (l : Fin (early k) → B)
    (r₁ : Fin (late k) → B) (x : D) (y : m ≤ late k) :
    trace act (merge (k:=k) l r₁) x (early k+m) = trace act r₁ (trace act l x (early k)) m := by
  induction m with
  | zero => exact trace_early _ _ _ _ (Nat.le_refl _)
  | succ m ih =>
    have h := early_late k
    have z : early k+m < k := by omega
    rw [← Nat.add_assoc,trace,dif_pos z,
      show (⟨early k+m,z⟩ : Fin k) = after k ⟨m,y⟩ from rfl,
      merge_after,ih (by omega),trace.eq_2 act r₁ _ m,dif_pos (show m < late k from y)]

theorem trace_merge (act : B → D → D) (l : Fin (early k) → B)
    (r₁ : Fin (late k) → B) (x : D) :
    trace act (merge (k:=k) l r₁) x k = trace act r₁ (trace act l x (early k)) (late k) := by
  simpa only [early_late] using trace_late act l r₁ x (Nat.le_refl _)

theorem trace_agree {v w : Fin k → B} (e : ∀ i, i.val < m → w i = v i)
    (act : B → D → D) (x : D) : trace act w x m = trace act v x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [trace,trace.eq_2 act v _ m,ih (fun i h => e i (by omega))]
    split
    · rw [e _ (Nat.lt_succ_self _)]
    · rfl

abbrev travel (w : Fin k → Stage K n) (x : Fin n → K) (m : ℕ) :=
  trace Stage.act w x m

abbrev prices (w : Fin k → Stage K n) (q : Fin n → ℤ) (m : ℕ) :=
  trace Stage.pay w q m

theorem travel_ne (v : ∀ i, i.val < m → (w i).Valid) (z : x ≠ 0) :
    travel w x m ≠ 0 := by
  induction m with
  | zero => exact z
  | succ m ih =>
    have y := ih (fun i h => v i (by omega))
    change trace Stage.act w x (m+1) ≠ 0
    rw [trace]
    split
    · exact (v _ (Nat.lt_succ_self _)).act_ne y
    · exact y

omit [Field K] in
theorem prices_eq (w : Fin k → Stage K n) (q : Fin n → ℤ) (e : m ≤ k) (i : Fin n) :
    prices w q m i = q i + ∑ a, if a.val < m then (w a).shift i else 0 := by
  induction m with
  | zero => simp [prices,trace]
  | succ m ih =>
    let t : Fin k := ⟨m,e⟩
    have g (a : Fin k) :
        (if a.val < m+1 then (w a).shift i else 0) =
        (if a.val < m then (w a).shift i else 0) +
        (if a = t then (w t).shift i else 0) := by
      by_cases b : a = t
      · subst a; simp [t]
      · have h : a.val ≠ m := fun u => b (Fin.ext u)
        rw [if_neg b,add_zero]
        simp only [show a.val < m+1 ↔ a.val < m by omega]
    change trace Stage.pay w q (t.val+1) i = _
    rw [trace_step,Stage.pay]
    simp only [g,sum_add_distrib]
    change prices w q m i + _ = _
    rw [ih (by omega)]
    simp [add_assoc]

end
end FastLDMI.Adapt
