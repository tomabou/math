import FastLDMI.Window.Session.Sparse
import FastLDMI.Rack.Frame

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Session
open Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}
variable {t m₀ k₀ : ℕ} {z : List (List (Slot V K))}
variable {x y : Tray V K}
variable {s o : Live V K}
namespace Add
variable {R S : Finset V} {u r₀ : List V}

def choose (p : V → Result Bool) : List V → Result (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i::u =>
    let a := p i
    let b := choose p u
    ⟨if a.value then i::b.value else b.value,
      a.cost+b.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,.write,.write]⟩

omit [DecidableEq V] in
theorem chosen (p : V → Result Bool) (u : List V) (w : ∀ i, (p i).cost ≤ n) :
    (choose p u).value = u.filter (fun i => (p i).value) ∧
      (choose p u).cost ≤ 3+(n+9)*u.length := by
  induction u with
  | nil => exact ⟨rfl,Nat.le_add_right _ _⟩
  | cons i l ih =>
    simp only [choose,List.filter_cons,ih.1,List.length_cons,steps,List.length_nil]
    have := w i
    exact ⟨trivial,by rw [mul_add,mul_one];omega⟩

theorem choose_ok (v : Axis V) (R : Finset V) (p : V → Result Bool)
    (h : ∀ i, (p i).value ↔ i ∈ R) (w : ∀ i, (p i).cost ≤ n) :
    let y := choose p v.indices
    (∀ i, i ∈ y.value ↔ i ∈ R) ∧ y.value.Nodup ∧ y.value.length = R.card ∧
      y.cost ≤ 3+(n+9)*v.len := by
  obtain ⟨u,t⟩ := chosen p v.indices w
  let r := (choose p v.indices).value
  have e (i : V) : i ∈ r ↔ i ∈ R := by simp [r,u,h,v.contains]
  have y : r.Nodup := by rw [show r = _ from u]; exact v.nodup.filter _
  exact ⟨e,y,by rw [← List.toFinset_card_of_nodup y,show r.toFinset = R by ext; simp [e]],t⟩

def strips (v : Axis V) (R S : Finset V) (X Y : Matrix V V K) :=
  let p := choose (fun i => ⟨decide (i ∈ R),steps [.read,.read,.read]⟩) v.indices
  let q := choose (fun i => ⟨decide (i ∈ S),steps [.read,.read,.read]⟩) v.indices
  let r := choose (fun i => ⟨decide (i ∈ R ∧ i ∉ S),
    steps [.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩) v.indices
  let w := cells X Y p.value q.value
  let t := cells w.value Y q.value r.value
  (⟨t.value,p.cost+q.cost+r.cost+w.cost+t.cost+steps [.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (Matrix V V K))

end Add
end Session

end
end FastLDMI.Gliding
