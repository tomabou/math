import FastLDMI.Window.Handshake
import FastLDMI.DTree.Scan

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree DTree.Match Arms.Dag MM Blocking.Emit
noncomputable section

namespace Bill
variable {T V P Q K : Type} [Field K] [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {A : LDMI.Mat (Axes T V) K}
  {f : Access T V K} {m n κ : ℕ} {γ : Fin m → T} {δ : Fin n → V}
  {u : List T} {l w : List V} {r : ℕ}

/-!
# Variable work per scalar entry in the duplicated-port search

The matrix is a view of a changing table. We use exactly the same
shortest procedure as the branch search and re-estimate each of its
accesses, allowing the cost of a pending rank update.
-/

structure Reads (f : Access T V K) (A : LDMI.Mat (Axes T V) K) (κ : ℕ) : Prop where
  entry : ∀ i j, (f i j).value = A i j
  time : ∀ i j, (f i j).cost ≤ κ

theorem enlarge {a b c x : ℕ} (h : a+b ≤ c) (g : x ≤ (κ+1)*b) : a+x ≤ (κ+1)*c := by
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  rw [mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left a (Nat.succ_pos κ)) g

private theorem cutting {a b c u v : ℕ}
    (p : a ≤ 19+19*v+11*v)
    (q : b ≤ 19+19*u+11*(v+v))
    (s : c ≤ (20+(κ+22))*(u+(v+v)+1)^2) :
    a+b+c+10 ≤ (κ+1)*(800*(u+v+1)^2) := by
  have i : (20+(κ+22))*(u+(v+v)+1)^2 ≤ (κ+1)*(142*(u+(v+v)+1)^2) := by
    rw [← mul_assoc]
    gcongr; omega
  have h : a+b+10+142*(u+(v+v)+1)^2 ≤ 800*(u+v+1)^2 := by
    nlinarith [Nat.zero_le (u*v)]
  have y := enlarge h (s.trans i)
  omega

omit [Fintype V] [Fintype T] [DecidableEq T] [DecidableEq V] in
theorem table (u : Index P) (v : Index Q) (α : P → T) (β : Q → V)
    (e : Reads f A κ) :
    (smallTable u v α β f).value = restricted A α β ∧
      (smallTable u v α β f).cost ≤ (κ+1)*(800*(u.len+v.len+1)^2) := by
  let w := v.add v
  let r := u.add w.value
  let t := fun i j =>
    let x := f (tag α β i) (tag α β j)
    (⟨x.value,x.cost+22⟩ : Result K)
  have c : ∀ i j, (t i j).cost ≤ κ+22 := fun i j =>
    Nat.add_le_add_right (e.time _ _) _
  obtain ⟨g,h⟩ := r.value.table_spec t (restricted A α β)
    (fun _ _ => e.entry _ _) c
  have a : w.cost ≤ _ := v.add_cost v
  have b : r.cost ≤ _ := u.add_cost w.value
  rw [Index.length w.value,Fintype.card_sum,← v.length] at b
  rw [Index.length r.value,Fintype.card_sum,Fintype.card_sum,← v.length,← u.length] at h
  change (r.value.table t).value = _ ∧ w.cost+r.cost+(r.value.table t).cost+10 ≤ _
  exact ⟨g,cutting a b h⟩

end Bill

end
end FastLDMI.Gliding
