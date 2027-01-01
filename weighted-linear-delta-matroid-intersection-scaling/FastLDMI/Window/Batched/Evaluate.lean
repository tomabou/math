import FastLDMI.Window.Batched.Encode

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}
open Arms.Dag
variable {V : Type} [DecidableEq V] {j i : V}
variable {a b₀ : Line V K} {l r₀ : List (Line V K)} {v : Axis V}

def relabel (v : Axis V) (e : V ≃ Fin n) (Y : Mat K n n) :=
  Pulse.tab v fun i => Pulse.tab v fun j => do
    let a ← Pulse.read e i
    let b ← Pulse.read e j
    let w ← Pulse.read Y a
    Pulse.read w b

theorem relabel_spec (v : Axis V) (e : V ≃ Fin n) (Y : Mat K n n) :
    (relabel v e Y).val = (fun i j => Y (e i) (e j)) ∧
    (relabel v e Y).time ≤ 40*(v.len+1)^2 := by
  refine ⟨by simp [relabel,Pulse.tab_val,Pulse.read],?_⟩
  unfold relabel
  refine (Pulse.tab_le (n:=4+v.len*(15+4)) v
    (fun _ => Pulse.tab_le (n:=15) v (fun _ => le_rfl))).trans ?_
  nlinarith

def run (d : MM.Bank) (h : 0 < b) (v : Axis V) (l : List (Line V K)) :
    Result (Matrix V V K) :=
  let e := permutation v l
  let w := Pulse.vector l
  let y := unpack d (Nat.mul_pos h h) b e.value w.val
  let z := relabel v e.value y.value
  ⟨Matrix.of z.val,e.cost+w.time+y.cost+z.time+steps [.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.write]⟩

def base (C ε : ℝ) (N : ℕ) := 2000 + rate C ε N

structure Batch (d : MM.Bank) (ε C : ℝ) (N n b : ℕ) : Prop where
  fast : MM.Bank.Performance d ε C
  sound : d.Good
  pos : 0 < b
  sign : 0 ≤ ε
  size : b*b ≤ N
  width : b*b ≤ 10*(n+1)

theorem prepCost (r s : ℕ) (w : s ≤ 10*(r+1)) :
    prepTime r s+s*7+30 ≤ 960*(r+1)^2 := by
  unfold prepTime loopCost
  nlinarith [Nat.mul_le_mul_right r w]

theorem evaluate (x : Batch d ε C N v.len b) (r : Regular l H)
    (t : H ≤ 2*b) (w : l.length ≤ 10*(v.len+1)) :
    let y := run d x.pos v l
    y.value = Matrix.of (contribution l) ∧
      y.cost ≤ base C ε N * (v.len+1) * (l.length*b+(v.len+1)) := by
  let e := (permutation v l).value
  have q := relabel_spec v e (left e l.get * right e l.get)
  simp only [run,Pulse.vector_val,unpack_eq x.sound (Nat.mul_pos x.pos x.pos) x.pos (permutation v l).value l.get (r.support _),Pulse.vector_time]
  refine ⟨?_,?_⟩
  · rw [q.1]
    ext i j; exact product l e i j
  have c := square x.fast x.sign K (r.convex v) (r.bound e) x.pos t rfl x.size x.width w
  have z := perm_time v w
  have a : prepTime v.len l.length + l.length*7 + 30 ≤ 960 * (v.len+1)^2 := prepCost _ _ w
  have u : (v.len+1)^2 ≤ (v.len+1)*(l.length*b+(v.len+1)) := by
    rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  unfold base
  rw [add_mul,add_mul]
  simp only [steps,List.length_cons,List.length_nil]
  unfold e at *
  linarith only [a,z,c,u,q.2]

end Batched

end
end FastLDMI.Gliding
