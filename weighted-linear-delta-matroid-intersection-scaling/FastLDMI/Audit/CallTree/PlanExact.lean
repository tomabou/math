import FastLDMI.Audit.CallTree.Plan

/-! # Soundness and completeness of action replay -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


namespace Plan

theorem erase (m : Plan r) {y : A} {l : List Piece} (t : m.performs y l) :
    r y (duration l) := by
  induction m generalizing l with
  | «calc» q =>
    rw [performs] at t
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨rfl,rfl⟩
  | invoke op q =>
    rw [performs] at t
    obtain ⟨e,rfl,rfl⟩ := t
    exact ⟨e.ticks,e.run,by simp [duration,Piece.ticks,Nat.add_assoc]⟩
  | number p q =>
    rw [performs] at t
    obtain ⟨rfl,rfl⟩ := t
    rw [duration_append,duration_steps,(Steps.prog_exact p q.val).2]
    exact ⟨(Steps.prog_exact p q.val).1,rfl⟩
  | chain p q ih jh =>
    rw [performs] at t
    obtain ⟨x,i,j,a,b,rfl⟩ := t
    refine ⟨x,duration i,duration j,ih a,jh x b,?_⟩
    rw [duration_append,duration_append]
    rfl
  | branch v p q ih jh =>
    rw [performs] at t
    obtain ⟨i,a,rfl⟩ := t
    rw [duration_append]
    refine ⟨duration i,?_,rfl⟩
    cases v
    · exact jh a
    · exact ih a
  | decode o p ih =>
    rw [performs] at t
    obtain ⟨x,i,rfl,a,rfl⟩ := t
    rw [duration_append]
    exact ⟨duration i,ih x a,rfl⟩

theorem expand (m : Plan r) {y : A} {k : ℕ} (t : r y k) :
    ∃ l, m.performs y l ∧ duration l = k := by
  induction m generalizing k with
  | «calc» q =>
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨[.calc q],by rw [performs];exact ⟨rfl,rfl⟩,rfl⟩
  | invoke op q =>
    obtain ⟨t,p,rfl⟩ := t
    refine ⟨[.calc q,.step .jump,.task op q.val ⟨y,t,p⟩,.step .jump],?_,?_⟩
    · rw [performs]
      exact ⟨⟨y,t,p⟩,rfl,rfl⟩
    · simp [duration,Piece.ticks,Nat.add_assoc]
  | number p q =>
    obtain ⟨rfl,rfl⟩ := t
    refine ⟨[.calc q,.step .jump] ++ (Steps.runProg p q.val).events.map Piece.step,?_,?_⟩
    · rw [performs]
      exact ⟨(Steps.prog_exact p q.val).1.symm,rfl⟩
    · rw [duration_append,duration_steps,(Steps.prog_exact p q.val).2]
      rfl
  | chain p q ih jh =>
    obtain ⟨x,a,b,h,g,rfl⟩ := t
    obtain ⟨i,e,rfl⟩ := ih h
    obtain ⟨j,f,rfl⟩ := jh x g
    refine ⟨i ++ [.step .store] ++ j,?_,?_⟩
    · rw [performs]
      exact ⟨x,i,j,e,f,rfl⟩
    · rw [duration_append,duration_append]
      rfl
  | branch v p q ih jh =>
    obtain ⟨a,h,rfl⟩ := t
    rw [show (2:ℕ) = duration [.step .load,.step .branch] from rfl]
    have e : ∃ i, (if v then p.performs else q.performs) y i ∧ duration i = a := by
      cases v
      · exact jh h
      · exact ih h
    obtain ⟨i,f,rfl⟩ := e
    exact ⟨_,by rw [performs];exact ⟨i,f,rfl⟩,duration_append _ i⟩
  | decode o p ih =>
    obtain ⟨a,h,rfl⟩ := t
    cases o with
    | none => exact False.elim h
    | some x =>
      obtain ⟨i,g,rfl⟩ := ih x h
      refine ⟨[.step .tag,.step .branch,.step .load] ++ i,?_,duration_append _ i⟩
      rw [performs]
      exact ⟨x,i,rfl,g,rfl⟩

theorem exact_iff (m : Plan r) (y : A) (t : ℕ) :
    r y t ↔ ∃ l, m.performs y l ∧ duration l = t :=
  ⟨m.expand,by rintro ⟨i,e,rfl⟩;exact m.erase e⟩

end Plan

end
end FastLDMI.CallTree
