import FastLDMI.Window.Work.Job

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}

namespace Operating
variable (u : Operating M q c p P R s d) (h : Load Q D P R A B)
include u h

theorem job (i : V) : Appropriate D s P i (Q.job D.hub d i) := by
  by_cases m : i ∈ P
  · have t := (h.good.mask i).mpr m
    rw [Agenda.job]
    simp only [u.program.mode,t,if_true]
    by_cases e : s.mode i = .off
    · rw [if_pos e,u.program.memo.sleep _ (u.region.support _ m e) e,Desk.has]
      split
      · exact ⟨m,e,by assumption⟩
      intro _ k
      rcases k with y|y
      · exact (by assumption : s.seen i ≠ true) y.2
      exact y.active e
    rw [if_neg e,u.program.stamp,u.program.owner]
    split
    · exact ⟨m,by assumption⟩
    exact fun _ k => (by assumption : ¬s.waits D i)
      (k.resolve_left fun z => e z.1)
  have t := mt (h.good.mask i).mp m
  simp only [Agenda.job,t,if_false]
  exact fun z => (m z).elim

theorem ignite [DecidableEq K] (g : Pending D s P (i::l)) (m : i ∈ P)
    (x : s.starts i) (κ : ℕ) :
    Checked M q c p P R s l A B κ ((Q.ignite D.hub d i l).cost+62)
      (Q.ignite D.hub d i l).value := by
  have r := h.good
  have y := (State.has_tag (u.context.valid.shape.star i)).1.trans x.1
  have a := u.program.memo.sleep _ (u.region.support _ m x.1) x.1
  have b := u.program.memo.sleep _ (u.region.support _ (u.region.hub _ m) y) y
  have z : s.Next D (some (s.wake D i)) := .wake i x
  have v (j) := r.family j (D.hub i)
  have t := Power.star (a := A) (b := B) u.context.valid x
    (fun j n => (v j).mp n) (r.nodup _)
  have eq : pairs q (s.wake D i) = pairs q s := Power.same rfl
  simp only [Agenda.ignite,a,b,(push_ok ..).1,(push_ok ..).2,Desk.wake_cost,steps,
    List.length_nil,List.length_cons,List.length_append]
  refine ⟨_,z,⟨u.context.next z,u.program.awaken u.context.valid x,u.region.wake u.context.valid m x⟩,
    ?_,⟨by omega,by rw [eq]⟩,?_⟩
  · intro j n y
    by_cases k : D.hub j = D.hub i
    · exact List.mem_append_left _ ((v j).mpr k)
    obtain ⟨a,b⟩ := u.context.valid.other_state x k
    have eq : j ≠ i := fun t => k (congrArg D.hub t)
    apply List.mem_append_right
    apply (List.mem_cons.mp (g j n ?_)).resolve_left eq
    rcases y with y|y
    · exact .inl ⟨b.symm.trans y.1,y.2⟩
    right
    refine ⟨y.1,?_⟩
    have r := y.2
    rwa [State.free,a,b] at r
  apply bill (k := (Q.family (D.hub i)).length)
  · rw [List.length_append,rate,eq]; omega
  have u := minimum κ
  rw [mul_add,mul_one]
  have p := Nat.mul_le_mul_right (Q.family (D.hub i)).length u
  omega

end Operating

end
end FastLDMI.Gliding
