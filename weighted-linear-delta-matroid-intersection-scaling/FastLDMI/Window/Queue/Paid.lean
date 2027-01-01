import FastLDMI.Window.Queue.Finish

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

def pay (C ε : ℝ) (N : ℕ) := 2*Batched.base C ε N + 200

theorem bill (A n b k m : ℕ) (e : k+m ≤ 10*(n+1)) :
    (3+9*m) + A*(n+1)*(k*b+(n+1)) + A*(n+1)*(m*b+(n+1)) + 60*(n+1)^2 + 17 ≤
    (2*A + 200)*(n+1)*((k+m)*b+(n+1)) := by
  have v : m ≤ 10*(n+1) := by omega
  ring_nf; omega

theorem Valid.finish_ok (z : x.Valid) (g : Batched.Batch d ε C N v.len b)
    (r : Room x.tape H) (t : H ≤ 2*b) (w : x.tape.length ≤ 10*(v.len+1)) (c : Bool) :
    (finish v d g.pos c x).value = x.apply c ∧
      (finish v d g.pos c x).cost ≤ pay C ε N * (v.len+1) * (x.tape.length*b+(v.len+1)) := by
  obtain ⟨a,y⟩ := z.wires.regular r
  have e := z.wires.length
  obtain ⟨j,l⟩ := Batched.evaluate g a t (by omega)
  obtain ⟨k,m⟩ := Batched.evaluate g y t (by simp; omega)
  rw [List.length_reverse] at m
  obtain ⟨u,p⟩ := final_eq v c x.base (Matrix.of (Batched.contribution x.up))
    (Matrix.of (Batched.contribution x.down.reverse))
  simp only [finish,rev_eq,List.append_nil,j,k,u,steps,List.length_cons,List.length_nil]
  refine ⟨?_,?_⟩
  · ext i j
    simp only [Matrix.of_apply,apply,total,Batched.contribution_reverse]
  rw [← e]
  exact le_trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left l _) m) p) _)
    (bill _ _ _ _ _ (e ▸ w))

end Tray

end Queue

end
end FastLDMI.Gliding
