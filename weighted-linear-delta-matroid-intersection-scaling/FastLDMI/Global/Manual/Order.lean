import FastLDMI.Global.Manual.Node

/-! # Ordering the children and measuring the traversal -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


def order (v : Axis V) (s : List V) (j : V) := do
  let l ← roll s ref [] fun i t => do
    let b ← equal v i j
    test b (fun _ => ref t) (fun _ => Pulse.cons i t)
  Pulse.cons j l

theorem order_val (v : Axis V) (s : List V) (j : V) :
    (order v s j).val = j :: s.filter (fun i => decide (i ≠ j)) := by
  rw [order,bind_val,roll_val]
  simp only [ref_val,bind_val,equal,test_val,decide_eq_true_eq,Pulse.cons,List.cons.injEq,true_and]
  induction s with
  | nil => rfl
  | cons i l ih => by_cases n : i=j <;> simp [n,ih,List.filter_cons]

theorem order_ok (v : Axis V) (t : Types s C m) (p : Spoke.Top C m h) :
    (order v s h).Ensures (fun l => HeavyFirst l C m h) (9+s.length*18) := by
  constructor
  · rw [order_val]
    refine ⟨⟨List.nodup_cons.mpr ⟨by simp,t.1.filter _⟩,?_⟩,rfl⟩
    rw [← t.2]
    have g := p.1
    rw [← t.2,List.mem_toFinset] at g
    ext i
    by_cases a : i = h <;> simp [a,g]
  unfold order
  have y := roll_le (n:=1) (m:=11) s (p:=ref) [] (fun i t => do
      let b ← equal v i h
      test b (fun _ => ref t) (fun _ => Pulse.cons i t))
    (fun _ => le_rfl)
    (by intro i t;simp only [bind_time,equal,test_time,ref_time,Pulse.cons];split <;> decide)
  simp only [bind_time,Pulse.cons] at y ⊢;omega

theorem total (pos : 0 < k)
    (z : (∑ i ∈ sons C m, (part C m i).card) = C.card) :
    (∑ i ∈ sons C m, (k*(part C m i).card-1)) + (sons C m).card = k*C.card := by
  have t : (∑ i ∈ sons C m, ((k*(part C m i).card-1)+1)) =
      ∑ i ∈ sons C m, k*(part C m i).card := by
    refine sum_congr rfl fun i p => ?_
    have y : 0 < (part C m i).card := card_pos.mpr ⟨i,childAt p⟩
    exact Nat.sub_add_cancel (Nat.mul_pos pos y)
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,← mul_sum,z] using t

theorem length_sum (a : Types s C m) :
    (s.flatMap z).length = ∑ i ∈ sons C m, (z i).length := by
  rw [← a.2,List.sum_toFinset _ a.1,List.length_flatMap]

theorem Outline.count (r : Outline v γ d u A S) : S.length ≤ 2*A.scope.card-1 := by
  induction r with
  | point a => simp [a]
  | pair a b => simp [a]
  | fork z w p f _ ih =>
    have n := total (by decide : 0<2) w.parts
    have s := sum_le_sum ih
    rw [List.length_cons,length_sum f.1]
    have := w.many; dsimp only [family] at s ⊢;omega

end
end FastLDMI.Global.Manual
