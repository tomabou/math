import NR53.CraneBound
import NR53.CountHead

/-! Each depth on a branch uses one pivot occurrence, including unary nodes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}
open Phys Phys.BranchOrder
variable {c : BranchOrder.Chart F} {D₀ : ℕ}
open Phys.Bands Phys.Reader.Collect Phys.Roll
variable {γ : Fin n → Bool} {h : Fin n → Pile F} {L : Set (Fin n)}
  {i₀ j₀ k₀ : Fin n} {x : Cabinet F} {f₀ : Fin n → ℕ} {u₀ h₀ : ℕ}

theorem depth_from_leads (t : Bands.Tree γ h L j₀) (a : i₀ ∈ L)
    (p : ∀ k ∈ L, Pile.leads (h k) k.val j₀.val ≤ f₀ k)
    (g : u₀ ≤ (h i₀).2.1) :
    u₀ ≤ ∑ k, f₀ k := by
  induction u₀ generalizing h L j₀ f₀ with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    cases t with
    | flat _ _ e => rw [e _ a] at g; omega
    | more z _ r u b _ =>
      let j : Fin n := ⟨_,u i₀ a⟩
      have f : i₀ ∈ childAt h L j := ⟨a,rfl⟩
      let x := fun k => f₀ k - if j₀ = k then 1 else 0
      have v (i) (q : i ∈ L) :
          Pile.leads (lower h i) i.val (Pile.top (h i)).2.1 + (if j₀ = i then 1 else 0) ≤
            f₀ i := by
        have w := p i q
        rw [Pile.leads_pop (r i q)] at w
        simp only [Fin.val_inj] at w
        exact w
      have m : d ≤ ∑ i, x i := by
        apply ih (b j ⟨_,f⟩) f
        · intro i q
          have e := v i q.1
          rw [q.2] at e
          unfold x
          omega
        change d ≤ (h i₀).2.1-1
        omega
      have o : (∑ i, x i) + (∑ i : Fin n, if j₀ = i then 1 else 0) ≤ ∑ i, f₀ i := by
        rw [← sum_add_distrib]
        refine sum_le_sum (fun i _ => ?_)
        by_cases q : j₀ = i
        · subst i
          have y := v j₀ z
          simp only [x,ite_true] at y ⊢
          omega
        simp [x,q]
      simpa using (Nat.add_le_add_right m _).trans o

/-! Convert the recorded mass bound into the height bound needed by the search index. -/
theorem initial_short (a : Bands.Ordered n x)
    (p : ∀ i : Fin n, x.1.1.1.1.2.1 i.val < n)
    (v : Phys.Reader.Collect.mass n (Phys.Roll.layer x) ≤ h₀) :
    Short (BranchOrder.chart n x) h₀ := by
  intro i b
  let j : Fin n := ⟨i,b⟩
  rw [show i = j.val from rfl, read_path]
  refine le_trans ?_ v
  apply depth_from_leads (a j) (show currentPin n x j = currentPin n x j from rfl) _ le_rfl
  intro k q
  change currentPin n x k = currentPin n x j at q
  rw [← q,currentPin,dite_eq_left (p k)]
  exact le_rfl

end NR53.Reserve.Borders
