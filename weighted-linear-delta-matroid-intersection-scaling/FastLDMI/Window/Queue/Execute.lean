import FastLDMI.Window.Queue.Tape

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
variable [Fintype V]
variable {x y : Tray V K}

def push (v : Axis V) (c : Bool) (x : Tray V K) : List (Slot V K) → Result (Tray V K)
  | [] => ⟨x,steps [.read,.jump,.write]⟩
  | a::l =>
    let y := push v c x l
    let z := Tray.insert v c y.value a
    ⟨z.value,y.cost+z.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.write]⟩

omit [Fintype V] in
theorem push_ok (v : Axis V) (c : Bool) (e : x.Valid) (r : Room (l++x.tape) H) :
    let y := push v c x l
    y.value.Valid ∧ y.value.tape = l++x.tape ∧
    y.value.apply c = apply c l (x.apply c) ∧
    y.cost ≤ 3+110*(v.len+1)*(H+1)*l.length := by
  induction l with
  | nil => exact ⟨e,rfl,rfl,by simp [push,steps]⟩
  | cons a l ih =>
    rw [List.cons_append] at r
    obtain ⟨u,t,b,k⟩ := ih r.tail
    obtain ⟨z,w,p,q⟩ := u.insert_ok (by rw [t];exact r.tail) (r.legal _ List.mem_cons_self) v c
    simp only [push]
    refine ⟨z,by rw [w,t,List.cons_append],by rw [p,b,apply_cons],?_⟩
    simp only [steps,List.length_cons,List.length_nil]
    rw [mul_add,mul_one]
    nlinarith

def execute (v : Axis V) (d : MM.Bank) (h : 0 < b) (c : Bool)
    (l : List (Slot V K)) (X : Matrix V V K) : Result (Matrix V V K) :=
  let w := Tray.empty v X
  let q := push v c w.value l
  let r := Tray.finish v d h c q.value
  ⟨r.value,w.cost+q.cost+r.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.write]⟩

def cost (C ε : ℝ) (N : ℕ) := Tray.pay C ε N + 360

theorem payment (A n b k : ℕ) (h : 0 < b) : 20*(n+1)+(3+110*(n+1)*(2*b+1)*k)+
    A*(n+1)*(k*b+(n+1))+13 ≤ (A+360)*(n+1)*(k*b+(n+1)) := by
  have t := Nat.le_mul_of_pos_left k h
  have y := Nat.mul_le_mul_left n t
  ring_nf at t y ⊢
  omega

omit [Fintype V] in
theorem execute_ok (g : Batched.Batch d ε C N v.len b)
    (r : Room l (2*b)) (w : l.length ≤ 10*(v.len+1)) (c : Bool) (X : Matrix V V K) :
    (execute v d g.pos c l X).value = apply c l X ∧
      (execute v d g.pos c l X).cost ≤ cost C ε N*(v.len+1)*(l.length*b+(v.len+1)) := by
  obtain ⟨e,t,q,z⟩ := Tray.empty_ok v X c
  have p : Room (l++(Tray.empty v X).value.tape) (2*b) := by rw [t,List.append_nil]; exact r
  obtain ⟨j,u,o,k⟩ := push_ok v c e p
  rw [t,List.append_nil] at u
  obtain ⟨i,f⟩ := j.finish_ok g (by rw [u]; exact r) le_rfl (by rw [u];exact w) c
  rw [u] at f
  simp only [execute,i,o,q]
  exact ⟨trivial,le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add z k) f) _)
    (payment _ _ _ _ g.pos)⟩

end Queue

end
end FastLDMI.Gliding
