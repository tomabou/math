import FastLDMI.Window.Session.Hot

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

theorem emit_cost (n k t l A b : ℕ) (h : 0 < b) :
    100*(n+1)*(2*b+1)+12 + fare n b (A+600) 0 (k+1) + fare n b (A+600) l t ≤
      fare n b (A+600) 0 k + fare n b (A+600) l (t+2) := by
  have := Nat.le_mul_of_pos_right n h
  unfold fare; ring_nf at *; omega

theorem Raised.payment (q : Raised s o a c n b) (A : ℕ) :
    100*(n+1)*(2*b+1)+12 + o.debt n b (A+600) + total s n b (A+600) ≤
      s.debt n b (A+600) + total o n b (A+600) := by
  unfold Live.debt total
  rw [q.tray,q.log,q.tape,q.turns,List.length_cons,List.length_cons,
    show 2*(s.events.length+1)+s.turns b = (2*s.events.length+s.turns b)+2 by omega]
  exact emit_cost _ _ _ _ _ _ (lt_of_le_of_lt (Nat.zero_le _) q.hot.ticks)

def tick (mode : Bool) (v : Axis V) (d : MM.Bank) (h : 0 < b) (s : Live V K) :
    Result (Live V K) :=
  if s.elapsed+1 < b then
    ⟨⟨s.tray,s.log,s.elapsed+1⟩,steps [.read,.read,.read,.add,.read,.jump,.read,
      .read,.read,.read,.write,.write,.write]⟩
  else
    let z := Queue.Tray.finish v d h mode s.tray
    let q := Queue.Tray.empty v z.value
    ⟨⟨q.value,s.tray.tape::s.log,0⟩,z.cost+q.cost+steps [.read,.read,.read,.add,.read,
      .jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩

theorem tick_ok (mode : Bool) (g : Batched.Batch d ε C N v.len b)
    (q : Hot v.len b s) :
    Change mode s [] v.len b (rate C ε N) (tick mode v d g.pos s) := by
  unfold tick
  dsimp only
  split
  · rename_i a
    refine ⟨⟨q.query,q.logs,q.order,q.short,a⟩,rfl,rfl,
      by simp [Live.turns,add_assoc],0,rfl,?_⟩
    have y := refund v.len b (Queue.cost C ε N) s.tray.tape.length 0 g.pos
    simp only [mul_zero,zero_add] at y
    exact le_trans (Nat.add_le_add_right (by decide : 13 ≤ 3+20) _) y
  rename_i a
  obtain ⟨p,w⟩ := q.query.finish_ok g q.budget le_rfl q.short mode
  let Z := Queue.Tray.finish v d g.pos mode s.tray
  obtain ⟨r,e,k,z⟩ := Queue.Tray.empty_ok v Z.value mode
  refine ⟨⟨r,q.logs.cons q.budget q.short,?_,?_,g.pos⟩,?_,k.trans p,?_,1,rfl,?_⟩
  · rw [e]; exact ⟨⟨by simp,by simp⟩,fun _ => Nat.zero_le _⟩
  · rw [e]; simp
  · dsimp only [Live.events,List.flatten_cons]
    rw [e,List.nil_append]
  · simp only [Live.turns,List.length_cons,Nat.add_mul,Nat.one_mul]
    have := q.ticks; omega
  have i : Queue.Tray.pay C ε N ≤ Queue.cost C ε N := Nat.le_add_right ..
  have w' := w.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (v.len+1) i))
  dsimp only [Live.debt]
  rw [e,List.length_nil]
  have y := commit v.len b (Queue.cost C ε N) s.tray.tape.length 0 g.pos
  simp only [mul_zero,zero_add] at y
  apply le_trans _ y
  exact Nat.add_le_add_right ((Nat.add_le_add_right (Nat.add_le_add w' z) (30:ℕ)).trans
    (by omega)) _

end Session

end
end FastLDMI.Gliding
