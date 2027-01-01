import FastLDMI.Window.Queue.Insert

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
namespace Tray
variable {x y : Tray V K}

def rev {α : Type} (y : List α) : List α → Result (List α)
  | [] => ⟨y,steps [.read,.jump,.write]⟩
  | a::xs =>
    let z := rev (a::y) xs
    ⟨z.value,z.cost+steps [.read,.jump,.read,.read,.read,.write,.write,.jump,.write]⟩

theorem rev_eq {α : Type} (y z : List α) :
    rev y z = ⟨z.reverse ++ y,3+9*z.length⟩ := by
  induction z generalizing y with
  | nil => rfl
  | cons a z ih => simp only [rev,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      steps,List.length_nil,List.length_cons,Nat.mul_succ,add_assoc] <;> rfl

def finalize (v : Axis V) (c : Bool) (B F G : Matrix V V K) :=
  (order v).fill (fun _ => (0 : K)) fun i =>
    (order v).fill (0 : K) fun j =>
      ⟨B i j + (F i j + G i j) - if c then F j i + G j i else 0,
        steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.jump,.add,.add,.add,.add,.write]⟩

theorem final_eq (v : Axis V) (c : Bool) (B F G : Matrix V V K) :
    (finalize v c B F G).value =
      (fun i j => B i j + (F i j + G i j) - if c then F j i + G j i else 0) ∧
      (finalize v c B F G).cost ≤ 60*(v.len+1)^2 := by
  unfold finalize
  have p (i : V) := (order v).fill_spec (n:=26) (0 : K) (fun j =>
      ⟨B i j + (F i j + G i j) - if c then F j i + G j i else 0,
        steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.jump,.add,.add,.add,.add,.write]⟩)
        (fun j => B i j + (F i j + G i j) - if c then F j i + G j i else 0)
        (fun _ => rfl) (fun _ => le_rfl)
  refine ⟨((order v).fill_spec _ _ _ (fun i => (p i).1) (fun i => (p i).2)).1,?_⟩
  refine ((order v).fill_spec _ _ _ (fun i => (p i).1) (fun i => (p i).2)).2.trans ?_
  rw [show (order v).len = v.len from rfl]
  nlinarith

def finish (v : Axis V) (d : MM.Bank) (h : 0 < b) (c : Bool) (x : Tray V K) :
    Result (Matrix V V K) :=
  let q := rev [] x.down
  let w := Batched.run d h v x.up
  let z := Batched.run d h v q.value
  let y := finalize v c x.base w.value z.value
  ⟨Matrix.of y.value,q.cost+w.cost+z.cost+y.cost+steps [.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

end Tray

end Queue

end
end FastLDMI.Gliding
