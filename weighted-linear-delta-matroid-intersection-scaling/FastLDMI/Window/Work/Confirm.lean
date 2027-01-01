import FastLDMI.Window.Work.Ignite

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

theorem confirm [DecidableEq K] (g : Pending D s P (i::l)) (m : i ∈ P)
    (x : s.waits D i) (o : e.Serves D κ) (y : ∀ a, ¬s.clash D i a)
    (t : n ≤ 81+4*κ) (z : k ≤ (140+4*κ)*((d.tape.lookup p i).length+1)) :
    Checked M q c p P R s l A B κ (n+k+(Q.confirm e p d i l (s.ratio D i)).cost+26+62)
      (Q.confirm e p d i l (s.ratio D i)).value := by
  obtain ⟨a,b⟩ := u.program.post u.context.valid o x h.good.assist
  have r : s.Next D (some (s.commit D i)) := .commit i x y
  have v := (Power.post (a := A) (b := B) x).2
  have w := Power.grow u.program.tape u.context.keys x
  have f := h.small
  simp only [Agenda.confirm,(push_ok ..).1,(push_ok ..).2,steps,
    List.length_nil,List.length_cons]
  refine ⟨_,r,⟨u.context.next r,a,u.region.post m x⟩,?_,⟨by omega,by omega⟩,?_⟩
  · intro j t v
    by_cases h₁ : s.mode j = .off
    · apply List.mem_append_left
      exact List.mem_toFinset.mp (h.good.assist.symm ▸ u.region.support _ t h₁)
    rcases v with v|v
    · exact (h₁ v.1).elim
    have y : j ≠ i := by
      rintro rfl
      have q := v.1
      rw [State.stamp_new] at q
      omega
    apply List.mem_append_right
    apply (List.mem_cons.mp (g j t (.inr ⟨_,v.2⟩))).resolve_left y
    exact (State.stamp_old y).symm.trans v.1
  apply bill (k := Q.assist.length + (d.tape.lookup p i).length)
  · rw [List.length_append,rate]; omega
  simp only [unit,mul_add,add_mul,mul_one,one_mul,mul_assoc] at z b ⊢
  omega

end Operating

end
end FastLDMI.Gliding
