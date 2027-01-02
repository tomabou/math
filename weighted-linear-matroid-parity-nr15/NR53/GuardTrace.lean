import NR53.GuardPaid

/-! An exact trace counts only the iterations actually taken, even
when the caller passes a much larger recursion bound. -/
set_option autoImplicit false
namespace NR53.Guard
variable {X F : Type} [Field F] [DecidableEq F] {p : X → Bool} {b : X → X}

inductive Trace (p : X → Bool) (b : X → X) : X → ℕ → X → Prop
  | halt {x} (h : p x = false) : Trace p b x 0 x
  | more {x y n} (h : p x = true) (t : Trace p b (b x) n y) : Trace p b x (n+1) y

structure Ticket (p : X → Bool) (b : X → X) where
  inp : X
  out : X
  len : ℕ
  ok : Trace p b inp len out

def next (z : {i : Ticket p b // p i.inp = true}) : Ticket p b :=
  ⟨b z.val.inp,z.val.out,z.val.len-1,by
    rcases z with ⟨⟨x,y,n,t⟩,h⟩
    cases t with
    | halt v => exact (Bool.noConfusion (v.symm.trans h))
    | more _ t => exact t⟩

theorem length_pos (i : Ticket p b) (h : p i.inp = true) : 0 < i.len := by
  obtain ⟨x,y,n,t⟩ := i
  cases t with
  | halt v => exact (Bool.noConfusion (v.symm.trans h))
  | more => exact Nat.succ_pos _

theorem trace_paid {T : X → ℝ} (ht : Budget T) (pres : ∀ a, T (b a) = T a)
    (test : Paid F id p T) (act : Paid F id b T)
    {I : Type*} (x y : I → X) (n k : I → ℕ) (valid : ∀ i, Trace p b (x i) (n i) (y i))
    (large : ∀ i, n i ≤ k i) :
    Paid F (fun i => (x i,k i)) y (fun i => ((n i:ℝ)+1)*T (x i)) := by
  let U : Ticket p b → ℝ := fun i => T i.inp
  let R : Ticket p b → ℝ := fun i => ((i.len:ℝ)+1)*U i
  have e : Budget U := fun i => ht i.inp
  have le : ∀ i, U i ≤ R i := fun i => le_mul_of_one_le_left (e.nonneg i) (by simp)
  have base : ∀ i : Ticket p b, p i.inp = false → i.out = i.inp := by
    rintro ⟨x,y,n,t⟩ h
    cases t with
    | halt => rfl
    | more v => exact (Bool.noConfusion (h.symm.trans v))
  have recurs : ∀ j : {i : Ticket p b // p i.inp = true},
      (next j).len < j.val.len ∧ j.val.out = (next j).out ∧ U j.val + R (next j) ≤ R j.val := by
    intro j
    have pos := length_pos j.val j.property
    refine ⟨Nat.sub_lt pos Nat.one_pos,rfl,?_⟩
    simp only [R,U,next,pres,Nat.cast_sub pos,Nat.cast_one]
    exact le_of_eq (by ring)
  have r := Paid.guarded (a := Ticket.inp) (out := Ticket.out)
    (test := fun i => p i.inp) Ticket.len (@next X p b) e le base recurs
    (test.pull Ticket.inp) (act.pull fun j : {i : Ticket p b // p i.inp = true} => j.val.inp)
  exact r.pull fun i => ⟨⟨x i,y i,n i,valid i⟩,⟨k i,large i⟩⟩

end NR53.Guard
