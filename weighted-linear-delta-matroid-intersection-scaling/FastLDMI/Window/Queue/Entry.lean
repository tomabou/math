import FastLDMI.Window.Queue.Record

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

def scalar (i j : V) : List (Line V K) → Result K
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | a::l =>
    let t := scalar i j l
    ⟨a.src i * a.row j + t.value,t.cost+steps [.read,.jump,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.mul,.add,.write]⟩

omit [DecidableEq V] in
theorem scalar_spec (i j : V) (u : List (Line V K)) :
    scalar i j u = ⟨Batched.contribution u i j,3 + 14*u.length⟩ := by
  induction u with
  | nil => rfl
  | cons a l ih =>
    simp only [scalar,ih,Batched.contribution,List.map_cons,List.sum_cons,List.length_cons,
      steps,List.length_nil]
    congr 1

def entry (c : Bool) (x : Tray V K) (i j : V) : Result K :=
  let u := scalar i j (x.cell j)
  let y := scalar j i (x.cell i)
  ⟨x.base i j + u.value - if c then y.value else 0,
    u.cost+y.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.jump,.add,.add,.write]⟩

theorem Valid.entry_ok (z : x.Valid) (w : Room x.tape H) (c : Bool) (i j : V) :
    (entry c x i j).value = x.apply c i j ∧
      (entry c x i j).cost ≤ 30*(H+1) := by
  simp only [entry,scalar_spec,apply,of_apply,z.value,z.length,steps,List.length_cons,List.length_nil]
  have := w.top i; have := w.top j; exact ⟨trivial,by omega⟩

def column (v : Axis V) (c : Bool) (x : Tray V K) (h : V) :=
  (order v).fill (0 : K) fun i =>
    let t := entry c x i h
    ⟨-t.value,t.cost+steps [.read,.read,.read,.read,.add,.write]⟩

theorem Valid.column_ok (z : x.Valid) (w : Room x.tape H) (c : Bool)
    (v : Axis V) (h : V) :
    (column v c x h).value = (fun i => -x.apply c i h) ∧
    (column v c x h).cost ≤ 52*(v.len+1)*(H+1) := by
  obtain ⟨p,q⟩ := (order v).fill_spec (n:=30*(H+1)+6) (0 : K) (fun i =>
    let t := entry c x i h
    ⟨-t.value,t.cost+steps [.read,.read,.read,.read,.add,.write]⟩)
      (fun i => -x.apply c i h) (fun i => congrArg Neg.neg (z.entry_ok w _ _ _).1)
      (fun i => Nat.add_le_add_right (z.entry_ok w _ _ _).2 _)
  refine ⟨p,q.trans ?_⟩
  rw [show (order v).len = v.len from rfl]
  nlinarith

end Tray

end Queue

end
end FastLDMI.Gliding
