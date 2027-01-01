import FastLDMI.Window.Work.Run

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

theorem run [DecidableEq K] (g : Pending D s P l) (o : e.Serves D κ) (f : s.fuel < k) :
    Completed M q c p P R s l A B κ (Q.run e p k d l) := by
  induction k generalizing l d s with
  | zero => omega
  | succ k next =>
    induction l with
    | nil =>
      rw [Agenda.run]
      refine ⟨s,Evolve.stay _ _,u,g,Progress.same ..,?_⟩
      have m := minimum κ
      simp only [steps,List.length_nil,List.length_cons,rate,Nat.sub_self,mul_zero,add_zero,mul_one]
      omega
    | cons i l tail =>
      have b := u.task h g o
      rw [Agenda.run]
      simp only [steps,List.length_nil,List.length_cons]
      generalize (Q.task e p d i l).value = r at b ⊢
      cases r with
      | none =>
        obtain ⟨g,x⟩ := b
        obtain ⟨t,y,v,z,a,n⟩ := tail g
        refine ⟨t,y,v,z,a,?_⟩
        have j := bill_add (x := l.length) (r := 0)
          (show l.length ≤ l.length+0 from le_rfl) n
          (c := (Q.task e p d i l).cost) (by simpa using x)
        simpa only [Nat.zero_add,List.length_cons] using j
      | some z =>
        obtain ⟨t,y,v,m,a,r,b⟩ := b
        have g := (u.context.valid.advance y).2
        obtain ⟨i,t₁,v₁,m₁,a₁,n₁⟩ := next v m (by omega)
        obtain ⟨a₂,j⟩ := a.chain a₁
        refine ⟨i,(Evolve.step y).then_go t₁,v₁,m₁,a₂,?_⟩
        rw [j,List.length_cons]
        exact bill_add r n₁ b

theorem close [DecidableEq K] (g : Pending D s P l) (o : e.Serves D κ) :
    let y := Q.close e p d l
    ∃ t, Evolve D s t ∧ Operating M q c p P R t y.value ∧ Settled M t P ∧
      Progress q s t A B ∧ y.cost ≤ unit κ * (l.length+2 + rate q s t A B) := by
  have f : s.fuel < 3*Q.index.len+1 := by rw [Index.length]; exact Nat.lt_succ_of_le s.fuel_le
  obtain ⟨t,r,v,m,a,n⟩ := u.run h g o f
  refine ⟨t,r,v,v.region.settled v.context.valid m,a,?_⟩
  have j := minimum κ
  simp only [Agenda.close,steps,List.length_nil,List.length_cons]
  rw [show l.length+2+rate q s t A B = (l.length+1+rate q s t A B)+1 by omega,mul_add,mul_one]
  omega

end Operating

end
end FastLDMI.Gliding
