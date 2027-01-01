import FastLDMI.Window.Session.Step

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

theorem append_ok (mode : Bool) (g : Batched.Batch d ε C N v.len b)
    (q : Live.Good v.len b s) (u : Allowed v.len s l) :
    Change mode s l v.len b (rate C ε N) (append mode v d g.pos s l) := by
  have f := u.covered q
  obtain ⟨x,r,j,t⟩ := Queue.push_ok v mode q.query f
  unfold append
  dsimp only
  split
  · rename_i a
    refine ⟨⟨x,q.logs,?_,?_,a⟩,?_,j,?_,0,rfl,?_⟩
    · rw [r]; exact u.proved q
    · rw [r]; exact u.short
    · simp [Live.events,r]
    · simp [Live.turns,add_assoc]
    simp only [Live.debt,r,List.length_append]
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right t _) _) (refund _ _ _ _ _ g.pos)
  rename_i a
  obtain ⟨p,w⟩ := x.finish_ok g (by rw [r]; exact f) le_rfl (by rw [r];exact u.short) mode
  let Z := Queue.Tray.finish v d g.pos mode (Queue.push v mode s.tray l).value
  obtain ⟨c,e,h,z⟩ := Queue.Tray.empty_ok v Z.value mode
  refine ⟨⟨c,q.logs.cons (by rw [r]; exact f) (by rw [r]; exact u.short),?_,?_,g.pos⟩,
    ?_,h.trans (p.trans j),?_,1,rfl,?_⟩
  · rw [e]; exact ⟨⟨by simp,by simp⟩,fun _ => Nat.zero_le _⟩
  · rw [e]; simp
  · dsimp only [Live.events,List.flatten_cons]
    rw [e,r,List.nil_append,List.append_assoc]
  · simp only [Live.turns,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := q.ticks; omega
  rw [r,List.length_append] at w
  have i : Queue.Tray.pay C ε N ≤ Queue.cost C ε N := Nat.le_add_right .. 
  have w' := w.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (v.len+1) i))
  dsimp only [Live.debt]
  rw [e,List.length_nil]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add t w') z) _) _) (commit _ _ _ _ _ g.pos)

end Session

end
end FastLDMI.Gliding
