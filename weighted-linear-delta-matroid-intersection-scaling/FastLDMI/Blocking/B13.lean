import FastLDMI.Blocking.Solve
import FastLDMI.Blocking.Billing
import FastLDMI.MM.Fast

/-!
B13 for the tabulated root. The deterministic code may stop after an
arbitrary number of extensions. The cost depends on the actual number.
-/

namespace FastLDMI.Blocking.Root
open MM
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {n r t b : ℕ}
  {s : Shape n} {w : Board K s} {g : Seed} {ε C : ℝ}

def scale (size gains : ℕ) (ε : ℝ) :=
  (size:ℝ)^(2+ε) * Real.sqrt (1+(gains:ℝ))

def overhead (C ε : ℝ) := 2*(80000+groupRate C ε)

private theorem groups_le (h : b^2 ≤ 2*t) :
    (b:ℝ)+1 ≤ 2*Real.sqrt (1+(t:ℝ)) := by
  have hb : (b:ℝ)^2 ≤ 2*(t:ℝ) := by exact_mod_cast h
  have q : ((b:ℝ)+1)/2 ≤ Real.sqrt (1+(t:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ((b:ℝ)-1)]
  linarith

theorem solve_rate (h : Rate g ε C) (he : 0 < ε) (a : Skew w.2) (r : ℕ) :
    ValidList K s w r (solve g s r w).value ∧
    ((solve g s r w).cost:ℝ) ≤ overhead C ε * scale s.size (solve g s r w).value.length ε := by
  obtain ⟨v,b,hb,t⟩ := solve_ok (thin_ok h) (group_ok h he s) a r
  refine ⟨v,(Nat.cast_le.mpr t).trans ?_⟩
  let N := (s.size:ℝ)^(2+ε)
  let D := groupRate C ε
  have hC := h.pos
  have hD : 0 < D := by unfold D groupRate; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have h1 : 1 ≤ (s.size:ℝ) := by exact_mod_cast s.positive
  have hn : (s.size:ℝ)^2 ≤ N := by
    simpa [N] using Real.rpow_le_rpow_of_exponent_le h1 (show (2:ℝ) ≤ 2+ε by linarith)
  have hz : (⌊D*N⌋₊:ℝ) ≤ D*N := Nat.floor_le (mul_nonneg hD.le hN)
  have bound := groups_le hb
  have le : (b:ℝ) ≤ (b:ℝ)+1 := by linarith
  push_cast
  calc
    _ ≤ 80000*((b:ℝ)+1)*N + (D*N)*((b:ℝ)+1) := add_le_add
      (mul_le_mul_of_nonneg_left hn (by positivity)) (mul_le_mul hz le (by positivity) (by positivity))
    _ = (80000+D)*N*((b:ℝ)+1) := by ring
    _ ≤ (80000+D)*N*(2*Real.sqrt (1+((solve g s r w).value.length:ℝ))) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by unfold scale overhead D N; ring

theorem total (h : Rate g ε C) (he : 0 < ε) (a : Skew w.2) (r : ℕ) :
    ∃ L t, task g s r w L t ∧ ValidList K s w r L ∧
      (t:ℝ) ≤ overhead C ε * scale s.size L.length ε :=
  ⟨(solve g s r w).value,(solve g s r w).cost,rfl,solve_rate h he a r⟩

/-- B13 for any number of layers, including the even alternating
centre. Odd fixed pairs are represented by a matching centre. -/
theorem blocking_sweep (he : 0 < ε) :
    ∃ (g : Seed) (D : ℝ), 0 < D ∧ ∀ (K : Type) [Field K] [DecidableEq K]
      (n : ℕ) (s : Shape n) (r : ℕ),
      Scaling.Task.Deterministic (task (K := K) g s r) ∧
      ∀ w : Board K s, Skew w.2 →
        ∃ L t, task g s r w L t ∧ ValidList K s w r L ∧
          (t:ℝ) ≤ D * scale s.size L.length ε := by
  obtain ⟨g,C,h⟩ := narrow he
  have hc := h.pos
  refine ⟨g,overhead C ε,by unfold overhead groupRate; positivity,?_⟩
  intro K inst dec n s r
  exact ⟨deterministic _ _ _,fun _ a => total h he a r⟩

end
end FastLDMI.Blocking.Root
