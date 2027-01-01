import FastLDMI.Window.Work.Confirm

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

theorem collapse [DecidableEq K] (x : s.waits D i)
    (y : s.earliest D i a) (t : n ≤ 81+4*κ)
    (z : k ≤ (140+4*κ)*((d.tape.lookup p i).length+1)) (l : List V) :
    Checked M q c p P R s l A B κ (n+k+(Q.collapse D.hub d i a).cost+26+62)
      (Q.collapse D.hub d i a).value := by
  obtain ⟨r,f⟩ := u.program.resolve u.context.valid Q.index x y
  have j := u.program.choice u.context.valid x y
  have e : s.Next D (some (s.resolve i a)) := .resolve i a x y
  have v := (Power.join (a := A) (b := B) j).2
  have eq : pairs q (s.resolve i a) = pairs q s := by rw [j.1]; exact Power.same rfl
  have w := h.total
  simp only [Agenda.collapse,steps,List.length_nil,List.length_cons]
  refine ⟨_,e,⟨u.context.next e,r,?_⟩,?_,⟨by omega,by rw [eq]⟩,?_⟩
  · rw [j.1]; exact u.region.merge j.2.2.1
  · intro j m _
    exact List.mem_toFinset.mp (h.good.jobs.symm ▸ m)
  apply bill (k := Fintype.card V)
  · simp only [rate,eq]; omega
  have g := z.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (u.program.tape.upper i) _))
  rw [Index.length] at f
  simp only [unit,mul_add,add_mul,mul_one,one_mul,mul_assoc] at g ⊢
  omega

theorem task [DecidableEq K] (g : Pending D s P (i::l)) (o : e.Serves D κ) :
    Checked M q c p P R s l A B κ (Q.task e p d i l).cost (Q.task e p d i l).value := by
  have v := u.job h i
  simp only [Agenda.task,o.hub,steps,List.length_nil,List.length_cons]
  generalize Q.job D.hub d i = a at v ⊢
  cases a with
  | skip =>
    refine ⟨?_,(show 1+62+50 ≤ 1000 by decide).trans (minimum _)⟩
    intro j m x
    exact (List.mem_cons.mp (g _ m x)).resolve_left (fun t => (t ▸ v : Appropriate D s P j .skip) m x)
  | wake => exact u.ignite h g v.1 v.2 κ
  | examine =>
    obtain ⟨m,x⟩ := v
    obtain ⟨y,t⟩ := u.program.measure o x.active
    obtain ⟨y₀,k⟩ := u.program.collide o u.context x.active
    simp only [Agenda.examine,y,o.hub,steps,List.length_nil,List.length_cons]
    generalize (d.collision e p i (s.ratio D i)).value = r at y₀ ⊢
    cases r with
    | none => exact u.confirm h g m x o y₀ t k
    | some a => exact u.collapse h x y₀ t k l

end Operating

end
end FastLDMI.Gliding
