import FastLDMI.Window.Warm.Idle

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}

namespace Front
variable (h : Front C z E M q c p κ n P R s y) (α : (C.plan z E).FirstUp n i)
include h

include α

theorem restore (a : C.burst i = false) (x : s.mode i = .off) :
    (y.activate C z p i).value = (y.state.wake D.hub (z.target i)
      (Desk.record s (z.target i)) (Desk.record s (D.hub (z.target i)))).value ∧
    (y.activate C z p i).cost ≤ 100 + (70+2*κ)*(net q s i+1) := by
  have v := h.operating.program
  have t : y.transfer z i = Desk.record s (z.target i) :=
    (h.old_parent α a x).2.symm
  have e := h.book.ordered.assigned _ α.active
  have k := h.book.protect _ ((h.book.same e).trans a)
  have j := k.1.trans e
  have r := v.lookup h.book.now h.operating.context i
  simp only [Notebook.activate,h.book.now.hub,h.book.past.hub,v.mode,x,if_true,t,
    Desk.wake_cost,steps,List.length_nil,List.length_cons,j]
  rw [net_length y.state v h.operating.context.keys] at r
  by_cases m : E.hub i = i
  · rw [if_pos m,m]
    simp only [r.1]
    exact ⟨trivial,by have := r.2; omega⟩
  simp only [if_neg m]
  have g := (h.book.ordered.cell i α.active).resolve_left m
  rw [g]; exact ⟨rfl,by omega⟩

theorem activate (a : C.burst i = false) :
    (∃ t, Preview C z E M q c p P R i s t (y.activate C z p i).value) ∧
    (y.activate C z p i).cost ≤ 100 + (70+2*κ)*(net q s i+1) := by
  by_cases x : s.mode i = .off
  · obtain ⟨u,r⟩ := h.restore α a x
    rw [u]; exact ⟨⟨_,h.woken α a x⟩,r⟩
  have o := h.remains α (d := y.state)
    (by rw [a]; exact h.operating.program) (fun _ => x)
  simp only [Notebook.activate,h.book.now.hub,h.operating.program.mode,x,if_false,steps,
    List.length_nil,List.length_cons]
  exact ⟨⟨_,o⟩,by omega⟩

theorem launch :
    let l := (C.issue z i).value
    let r := y.introduce C z p i l
    (∃ t, Preview C z E M q c p P R i s t r.value) ∧
    r.cost ≤ unit κ*(1 + net q s i + (Fintype.card V+1)*weight l (C.burst i)) := by
  simp only [Notebook.introduce,steps,List.length_nil,List.length_cons]
  cases a : C.burst i with
  | false =>
    obtain ⟨u,v⟩ := h.activate α a
    refine ⟨u,?_⟩
    simp only [weight,Bool.false_eq_true,if_false,mul_zero,add_zero,
      unit,mul_add,add_mul,mul_assoc,mul_one,one_mul] at v ⊢
    omega
  | true =>
    obtain ⟨u,v⟩ := h.operating.program.enlist h.operating.context h.book.now (C.issue z i).value
    have r := h.remains α (d := (y.state.enlist C.now p (C.issue z i).value).value)
      (by rw [a]; exact u) (by simp [a])
    refine ⟨⟨_,r⟩,?_⟩
    simp only [weight,if_true,unit,mul_add,add_mul,mul_assoc,mul_one,one_mul] at v ⊢
    omega

end Front

end
end FastLDMI.Gliding
