import GMP.Hues.Find

/-!
# Two requested crests

Coincident endpoints cancel over the binary field. Otherwise a
successful first lookup terminates the query. A failed first lookup
returns its revised cursors to the second one.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Queries GMP.Near

abbrev Request := ℕ × Bool × Bands.Filter × Classes.Ban

def first (p : Request) : Header := (p.1,p.2.1,p.2.2.1.2.1)
def second (p : Request) : Header := (p.1,p.2.1,p.2.2.1.2.2)

def attempt (p : Desk × Request) : Run (Desk × ℕ) :=
  let b := p.2.2.2.2
  Cost.bind (frame find ((second p.2,b),p.1,first p.2,b)) fun v =>
  branch (Cost.eq v.2.2 0) (fun _ => find (v.2.1,v.1)) (fun _ => ret v.2)

def probe (p : Desk × Request) : Run (Desk × ℕ) :=
  branch (Cost.eq p.2.2.2.1.2.1 p.2.2.2.1.2.2)
    (fun _ => ret (p.1,0))
    (fun _ => attempt p)

theorem attempt_checked : Checked Bit attempt := by
  unfold attempt first second
  certify_cost [Checked.frame (W := Key) find_checked,find_checked]

theorem probe_checked : Checked Bit probe := by certify_cost [attempt_checked]

variable {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data} {x : Roster}

def EitherRow (a : Data) (u : Front (Fin N)) (p : Request) (i : ℕ) :=
  selected a u (first p) p.2.2.2 i ∨ selected a u (second p) p.2.2.2 i

def Accept (a : Data) (u : Front (Fin N)) (p : Request) (i : ℕ) :=
  p.2.2.1.2.1 ≠ p.2.2.1.2.2 ∧ EitherRow a u p i

private theorem test_eq {α : Type} (i j : ℕ) (p q : Unit → Run α) :
    branch (Cost.eq i j) p q =
      let v := if i = j then p () else q ()
      (v.1,1+v.2+1) := by
  by_cases h : i = j <;> simp [branch,Cost.eq,h]

theorem attempt_bound : ∃ c, ∀ {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data}
    {x : Roster}, Ready a u x → Hues.Valid u z → ∀ p : Request,
    let v := attempt ((x,z),p)
    Ready a u v.1.1.1 ∧ v.1.1.2 = z ∧ Union.Result (EitherRow a u p) v.1.2 ∧
      v.2 + bank v.1.1.1 ≤ bank x + c := by
  obtain ⟨c,hc⟩ := find_bound
  refine ⟨2*c+3,?_⟩
  intro N u z a x h ok p
  obtain ⟨live,eq,hit,cost⟩ := hc h ok (first p) p.2.2.2
  let left := find ((x,z),first p,p.2.2.2)
  have e : left.1.1 = (left.1.1.1,z) := Prod.ext rfl eq
  change Union.Result _ left.1.2 at hit
  change left.2 + bank left.1.1.1 ≤ _ at cost
  change Ready a u left.1.1.1 at live
  simp only [attempt,Cost.bind,frame,test_eq]
  by_cases miss : left.1.2 = 0
  · have none : ∀ i, ¬ selected a u (first p) p.2.2.2 i := by
      rwa [Union.Result,ite_eq_left miss] at hit
    have test : EitherRow a u p = selected a u (second p) p.2.2.2 := by
      funext i
      exact propext (or_iff_right (none i))
    obtain ⟨next,same,answer,bill⟩ := hc live ok (second p) p.2.2.2
    rw [ite_eq_left miss,e,test]
    exact ⟨next,same,answer,by dsimp only [left] at cost bill ⊢; omega⟩
  · rw [ite_eq_right miss]
    exact ⟨live,eq,by
      simp only [Union.Result,ite_eq_right miss] at hit
      change Union.Result _ left.1.2
      rw [Union.Result,ite_eq_right miss]
      exact .inl hit,by change left.2+(1+0+1)+1+bank left.1.1.1 ≤ _; omega⟩

theorem probe_bound : ∃ c, ∀ {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data}
    {x : Roster}, Ready a u x → Hues.Valid u z → ∀ p : Request,
    let v := probe ((x,z),p)
    Ready a u v.1.1.1 ∧ v.1.1.2 = z ∧ Union.Result (Accept a u p) v.1.2 ∧
      v.2 + bank v.1.1.1 ≤ bank x + c := by
  obtain ⟨c,hc⟩ := attempt_bound
  refine ⟨c+2,?_⟩
  intro N u z a x h ok p
  simp only [probe,test_eq]
  split
  · rename_i eq
    exact ⟨h,rfl,fun _ q => q.1 eq,by change 1+0+1+bank x ≤ _; omega⟩
  · rename_i ne
    have test : Accept a u p = EitherRow a u p := by
      funext i
      exact propext (and_iff_right ne)
    obtain ⟨next,same,hit,bill⟩ := hc h ok p
    rw [test]
    exact ⟨next,same,hit,by omega⟩

end GMP.Hues.Private
