import NR53.BatchFit

/-! Select the length-one, length-three and general fixed-width batches only in the short range. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route.Fifth
open Finset Len NR53.Ladder.Bands
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {a : State F}
  {d r b L j u q t : ℕ} {v : Answer} {y : Fragment} {z : Cursor} {p : Builder F}
  {δ : ℝ} {I : Type*} {T : I → ℝ}

abbrev Reply := ℕ × Answer

def firstBatch (a : State F) (b : ℕ) := Greedy.answer a.1 a.2 b (b^2)

def series (p : Builder F) (a : State F) (d b : ℕ) :=
  if d = 1 then firstBatch a b else
    if d = 3 then Third.run a.1 a.2 b else p.runAt a d b

theorem ones (h : Valid a) (p : 0 < b) (e : Hit a 1) :
    Attained a 1 b (firstBatch a b) := by
  have z : Greedy.Result a.1 a.2 (b ^ 2) (firstBatch a b) :=
    Greedy.done h p (pow_pos p _)
  rcases z with ⟨_,_,z⟩|⟨w,m,u⟩
  · obtain ⟨V,U,f,t⟩ := e
    have y := z _ _ f
    change distance (pairsAt a.1 a.2) V = 1 at t
    omega
  exact ⟨w,m,u.imp (fun f => f.ge) (fun f K T w => (show 1+1 ≤ 3 from by decide).trans (f K T w))⟩

theorem any_series (p : Builder F) (v : Valid a) (l : 0 < a.1.rows)
    (g : Floor a d) (m : Hit a d) (w : BatchFit a d b) :
    Attained a d b (series p a d b) := by
  unfold series
  split
  next e => subst d;exact ones v w.room.pos m
  next n =>
    split
    next e => subst d;exact Third.result _ _ v g m w.room.pos
    next k =>
      exact (p.ok _ _ (w.tall v l g m n k) _ w.room).result

/-! The block width is an explicit integer argument. The different searches use the same dimension and product budgets. -/
def W (δ : ℝ) (x : Input F) := oneRate (2+δ) x

theorem paid_common (h : 0 < δ) (c : p.Fast δ)
    (a : I → State F) (d b : I → ℕ) (v : ∀ i, Valid (a i))
    (l : ∀ i, 0 < (a i).1.rows) (g : ∀ i, Floor (a i) (d i))
    (w : ∀ i, Hit (a i) (d i)) (m : ∀ i, BatchFit (a i) (d i) (b i)) :
    Paid F (fun i => ((entry (a i),d i),b i))
      (fun i => series p (a i) (d i) (b i))
      (fun i => (b i:ℝ)*W δ (a i).1) := by
  let T := fun i => (b i:ℝ)*W δ (a i).1
  let inp := fun i => ((entry (a i),d i),b i)
  have u := unit_charged F h
  have z (i) : 0 < b i := (m i).room.pos
  have k : Budget T := fun i => one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast z i) (u.one (l i))
  have q (i) : b i^2 ≤ (a i).1.rows :=
    (m i).sq
  have x := Paid.input (F := F) (a := inp) (T := T)
  apply Paid.test (p := fun i => d i = 1) k (x.fst.snd.thenFixed (Fixed.var.eq (.num 1)) k)
  · let D := {i // d i = 1}
    have r := x.fst.fst
    have e := (x.snd.thenFixed (Fixed.var.times Fixed.var) k).congr
      (f := fun i => b i ^ 2) (fun i => (pow_two _).symm)
    have t := r.fst.fst.pair (r.fst.snd.pair (r.snd.pair (x.snd.pair e)))
    have f := (Greedy.paid_pass u.square u.thin u.power (fun i => (a i).1)
      (fun i => (a i).2) b (fun i => b i ^ 2) l z q v (fun _ => le_rfl)).mono
      (fun i => show _ ≤ T i from mul_le_mul_of_nonneg_left (u.cover _ (l i)) (Nat.cast_nonneg _))
    apply ((t.seq f).pull (fun i : D => i.val)).congr
    intro i;rw [series,ite_eq_left i.property];rfl
  · let D := {i // ¬d i = 1}
    let Z := fun i : D => T i
    have k₀ : Budget Z := fun i => k i
    have t := x.pull (fun i : D => i.val)
    apply Paid.test (p := fun i : D => d i = 3) k₀
      (t.fst.snd.thenFixed (Fixed.var.eq (.num 3)) k₀)
    · let E := {i : D // d i = 3}
      have sz (i : E) : Third.Size (a i).1.rows (b i) :=
        ⟨(m i).three i.property,q i⟩
      have low (i : E) : Floor (a i) 3 := by
        have e := g i;rw [i.property] at e;exact e
      have j := Third.paid_run u.thin u.power (fun i : E => (a i).1) (fun i => (a i).2)
        (fun i => b i) (fun i => v i) low sz
      have y := t.pull (fun i : E => i.val)
      apply ((y.fst.fst.pair y.snd).seq (j.mono (fun i =>
        show _ ≤ Z i from mul_le_mul_of_nonneg_left (u.cover _ (l i)) (Nat.cast_nonneg _)))).congr
      intro i;rw [series,ite_eq_right i.val.property,ite_eq_left i.property]
    · let E := {i : D // ¬d i = 3}
      have e (i : E) := (m i).tall (v i) (l i) (g i) (w i) i.val.property i.property
      let path := fun i : E => (⟨(a i,d i),b i,e i,(m i).room⟩ : Tower F)
      apply ((c.paid h).pull path).congr
      intro i;rw [series,ite_eq_right i.val.property,ite_eq_right i.property]

end NR53.Ordinary.Route.Fifth
