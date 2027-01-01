import FastLDMI.Tier.Focus.Filter

/-! # Billing variable-cost indexed loops and the filtered stream -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}

open Stream Material MM MM.Schur Polar.Frontier TimeSplit Sweep
variable {m n k H : ℕ} {e : V ≃ Fin m} {w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}
  {F : Jobs V K k} {i₀ j₀ : Fin k}
  {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ} {R : Matrix V V K}


theorem step_cost {A : Type} (x : A) {p : Fin k → A → Pulse A} (c : Fin k → ℕ)
    (v : ∀ i a, (p i a).time+9 ≤ c i)
    {t : ℕ} (h : t ≤ k) :
    (steps x p t h).time ≤ 3 + ∑ i ∈ Stream.setOf k t, c i := by
  induction t with
  | zero => rw [set_zero,sum_empty]; exact le_rfl
  | succ t ih =>
    let i : Fin k := ⟨t,h⟩
    have a := ih (Nat.le_of_succ_le h)
    have b := v i (steps x p t (Nat.le_of_succ_le h)).val
    rw [steps,sum_step c i]
    simp only [bind_time,ref_val,ref_time,Pulse.plus,i] at *
    omega

theorem all_cost {A : Type} (x : A) {p : Fin k → A → Pulse A} (c : Fin k → ℕ)
    (v : ∀ i a, (p i a).time+9 ≤ c i) :
    (steps x p k le_rfl).time ≤ 3 + ∑ i, c i := by
  simpa only [set_all] using step_cost x c v (le_refl k)

theorem fee_price (r : Axis V) (e : V ≃ Fin m) (w : Walk t y p q es x a b) :
    3 + ∑ i, fee r m es.length (es.get i) ≤ issuePrice m (a-p) (b-q) := by
  rw [fee_total,sum_get es (fun s => s.charge.1),
    sum_get es (fun s => s.charge.2),sum_get es (pairs r)]
  have i : es.length ≤ m := by
    have t := w.length.trans (Unroll.count_le _)
    rw [← r.length_eq,axis_length r e] at t; omega
  obtain ⟨j,l⟩ := w.paid
  rw [j,l,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  have z := Path.total w r
  rw [← r.length_eq,axis_length r e] at z
  have p := Nat.mul_le_mul (show m+(es.length+es.length)+1 ≤ 3*(m+1) by omega)
    (show es.length+(es.map fun s => s.charge.1).sum ≤
      m+1+(es.map fun s => s.charge.1).sum by omega)
  unfold issuePrice
  let L := (m+1)*(m+1+(es.map fun s => s.charge.1).sum)
  have u : m+1 ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have d : m^2 ≤ L := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc 3] at p
  unfold L at d u
  omega


theorem emit_time (t : Policy) (r : Axis V) (e : V ≃ Fin m) (w : Walk t y p q es x a b) :
    (emitUpper t r e es.get).time ≤ 48*(m+1)^2+issuePrice m (a-p) (b-q) := by
  refine (all_cost [] (p:=issue t r e es.get)
    (fun i => 32+r.len*17+fee r m es.length (es.get i)) ?_).trans ?_
  · intro i tail
    have v := testBig_time r t (es.get i)
    have z := produce_time r e es.get i tail
    simp only [issue,bind_time,test_time,Pulse.read,ref_time]
    split <;> omega
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,axis_length r e]
  have h := fee_price r e w
  have i : es.length ≤ m := by
    have z := w.length.trans (Unroll.count_le _)
    rw [← r.length_eq,axis_length r e] at z
    omega
  nlinarith


end
end FastLDMI.Tier.Focus
