import NR15.WP.Leaf

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Source
open Atlas
variable {x₁ x₂ : Head F} {pair : Duo F} {msg : Msg F}
  {p q o : Atlas R V A} {rows : Rows}

theorem evaluate_spec (g : DP.Open R V A) (u : Valid R V γ rows)
    (v : Leaf p γ x₁ a) (z : Leaf p γ x₂ b) :
    Result.ok R V A a b (test rows (x₁,x₂)) := by
  simp only [test,evaluate,v.view u,z.view u]
  exact answer_spec g v.small z.small v.pure z.pure u.seen v.live z.live

theorem test_failed (g : DP.Open R V A) (u : Valid R V γ rows)
    (v : Leaf p γ x₁ a) (z : Leaf p γ x₂ b)
    (m : (test rows (x₁,x₂)).2 = 0) :
    p.Agrees (name x₁) b ∧ kind x₁ = kind x₂ := by
  have o := evaluate_spec g u v z
  rw [Result.ok,ite_eq_left m] at o
  obtain ⟨t,w⟩ := o
  obtain ⟨i,_,y⟩ := z.live
  have k : a i ≠ 0 := fun e => y (by simp [w,e])
  refine ⟨?_,v.pure.common z.pure k y⟩
  obtain ⟨s,h⟩ := v.root
  exact ⟨t*s,fun j hj z => by simp [w,h _ hj z,mul_assoc]⟩

theorem test_won (g : DP.Open R V A) (u : Valid R V γ rows)
    (v : Leaf p γ x₁ a) (z : Leaf p γ x₂ b)
    (m : (test rows (x₁,x₂)).2 ≠ 0) :
    p.Win a b [] {(test rows (x₁,x₂)).1-1,(test rows (x₁,x₂)).2-1} := by
  have o := evaluate_spec g u v z
  rw [Result.ok,ite_eq_right m] at o
  apply win0 p o
  apply disjoint_iff_inter_eq_empty.mpr
  apply card_eq_zero.mp
  have t := card_sdiff_add_card_inter
    ({(test rows (x₁,x₂)).1-1,(test rows (x₁,x₂)).2-1} : Finset ℕ) V
  have l := card_insert_le ((test rows (x₁,x₂)).1-1) {(test rows (x₁,x₂)).2-1}
  rw [card_singleton] at l
  rw [o.ok.two] at t
  omega

theorem quick_test : Quick F (fun q : Rows × Duo F => charge q.1 q.2)
    (fun q => test q.1 q.2) := by
  let d (q : Rows × Duo F) := charge q.1 q.2
  let left (q : Rows × Duo F) := (side q.1 (kind q.2.1),vec (col q.2.1))
  let right (q : Rows × Duo F) := (side q.1 (kind q.2.2),vec (col q.2.2))
  have z := Quick.fixed (F:=F) d Fixed.var
  have a := (Quick.fixed d (show Fixed F left by unfold left;circuit)).after
    quick_clean (fun _ => le_max_left _ _)
  have b := (Quick.fixed d (show Fixed F right by unfold right;circuit)).after
    quick_clean (fun _ => le_max_right _ _)
  have u : Quick F d evaluate := z.first.pair
    ((z.second.first.second.first.pair a.second).pair
    (z.second.second.second.first.pair b.second))
  exact u.seq quick_answer (fun _ => rfl)

end Source
end NR15.WP
