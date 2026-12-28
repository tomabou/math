import GMP.Shortcut.Bound

/-!
# One deterministic solver with observable stopping tests

A successful test determines the whole mask and chronological trace.
A miss contributes every event of the prefix and preserves the input.
All checks and the continuation are fixed before reading the graph.
-/

namespace GMP.Shortcut

open GMP.Execution

def Guaranteed (fs : List Check) : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
      ∃! z : Log Answer, (compile fs p).Executes (n,a) z ∧
        GMP.Meets C (Endpoints.graph h) (erase z) ∧
        ∀ f ∈ fs, (f.eval (n,a)).1.2 = true → probe fs (n,a) = (.inl z.1,z.2)

variable {fs : List Check} {n m : ℕ} {B : ℕ} {C : ℝ} (G : Instance (Fin n) (Fin m))

private theorem combine (p : GraphicCode) (pos : 0 ≤ C)
    (correct : GMP.Meets C G (erase (p.eval (GMP.encode G))))
    (good : Result G fs (probe fs (GMP.encode G)).1)
    (length : (probe fs (GMP.encode G)).2.length ≤ B * Screen.overhead n m) :
    let z := (compile fs p).eval (GMP.encode G)
    GMP.Meets (B * Screen.factor + C) G (erase z) ∧
      ∀ f ∈ fs, (f.eval (GMP.encode G)).1.2 = true →
        probe fs (GMP.encode G) = (.inl z.1,z.2) := by
  have budget : 0 ≤ allowance n m := by
    by_cases hn : n = 0
    · simp [allowance,hn]
    rw [allowance_pos (Nat.pos_of_ne_zero hn)]
    exact Time.target_nonneg (Nat.pos_of_ne_zero hn) _
  have price : ((probe fs (GMP.encode G)).2.length : ℝ) ≤
      B * Screen.factor * allowance n m := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Screen.covered G) (Nat.cast_nonneg B))
    exact_mod_cast length
  rw [execution]
  generalize probe fs (GMP.encode G) = t at good price ⊢
  rcases t with ⟨a | x,es⟩
  · refine ⟨⟨good.1,good.2,?_⟩,fun _ _ _ => rfl⟩
    rw [add_mul]
    exact price.trans (le_add_of_nonneg_right (mul_nonneg pos budget))
  have input : x = GMP.encode G := good.1
  subst x
  refine ⟨⟨correct.1,correct.2.1,?_⟩,?_⟩
  · change ((es ++ (p.eval (GMP.encode G)).2).length : ℝ) ≤ _
    rw [List.length_append,Nat.cast_add,add_mul]
    exact add_le_add price correct.2.2
  intro f hf hit
  exact False.elim (Bool.false_ne_true ((good.2 f hf).symm.trans hit))

theorem guarantee (ok : ∀ f ∈ fs, Admissible f) (solved : ScalarTarget) :
    Guaranteed fs := by
  obtain ⟨B,bounds⟩ := bounded ok
  obtain ⟨p,C,pos,solves⟩ := solved
  refine ⟨p,B*Screen.factor+C,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) Screen.factor_nonneg) pos,?_⟩
  intro n m a h
  have done := solves n m (Endpoints.graph h)
  obtain ⟨_,⟨rfl,len,best,price⟩,_⟩ := done
  have b := bounds n m (Endpoints.graph h)
  have valid := combine (Endpoints.graph h) p pos ⟨len,best,price⟩ b.1 b.2
  rw [Endpoints.roundtrip h] at valid
  simp only [Code.executes_iff]
  exact ⟨_,⟨rfl,valid⟩,fun _ hy => hy.1.symm⟩

/-- The extra guarantee still entails the original uniform theorem. -/
theorem solve (h : Guaranteed fs) : MainStatement := by
  obtain ⟨p,C,pos,valid⟩ := h
  apply main_iff.mpr
  refine ⟨compile fs p,C,pos,?_⟩
  intro n m G
  have ok := valid n m (GMP.encode G).2 (Endpoints.encode_valid G)
  rw [Endpoints.graph_encode] at ok
  obtain ⟨z,⟨run,correct,_⟩,_⟩ := ok
  exact ⟨z,⟨(Code.executes_iff ..).mp run,correct⟩,fun _ e =>
    e.1.symm.trans ((Code.executes_iff ..).mp run)⟩

end GMP.Shortcut
