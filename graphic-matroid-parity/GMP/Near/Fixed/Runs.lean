import GMP.Near.Fixed.Pipeline

/-!
# Writing a sequence of equal owner numbers

An inner loop appends one number per output position. It also
works at width zero and does not inspect any earlier positions.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

def repeatNumber (i n : ℕ) (a : Array ℕ) :=
  loop n (fun _ t => appendCell (t,i)) a

theorem repeat_spec (i n : ℕ) (a : Array ℕ) :
    let z := repeatNumber i n a
    z.1.size = a.size+n ∧ z.2 ≤ 1+6*n ∧
      ∀ j < a.size+n, load z.1 j = if j < a.size then load a j else i := by
  induction n with
  | zero =>
    simp only [repeatNumber,loop,loopFrom,Nat.add_zero,Nat.mul_zero]
    exact ⟨trivial,le_rfl,fun _ hj => (ite_eq_left hj).symm⟩
  | succ n ih =>
    unfold repeatNumber at ih ⊢
    obtain ⟨size,cost,get⟩ := ih
    simp only [appendCell] at size cost get
    rw [loop_succ]
    simp only [appendCell,Array.size_push,size]
    refine ⟨rfl,by omega,?_⟩
    intro j hj
    rcases (show j ≤ a.size+n by omega).eq_or_lt with rfl|lt
    · rw [ite_eq_right (show ¬ a.size+n < a.size by omega),← size]
      simp [load]
    simpa only [load,Array.getElem?_push_lt (lt.trans_eq size.symm),
      Array.getElem?_eq_getElem (lt.trans_eq size.symm)] using get j lt

variable {F E : Type} [Field F] [DecidableEq F]
  {width : E × ℕ → ℕ} {count : E → ℕ}

def runStep (p : Formula F width) (i : ℕ) (x : E) (a : Array ℕ) :=
  Cost.bind (p.run (x,i)) fun n => repeatNumber i n a

def runs (len : Formula F count) (p : Formula F width) (x : E) :=
  Cost.bind (len.run x) fun n =>
  Cost.bind (newArray (Y := ℕ) ()) fun a => loop n (fun i => runStep p i x) a

theorem checkedRepeat : Checked F (fun v : (ℕ × ℕ) × Array ℕ =>
    keep v.1 (repeatNumber v.1.1 v.1.2 v.2)) := by
  have mv : Move F (fun z : ℕ × (ℕ × ℕ) × Array ℕ => (z.2.1,z.2.2,z.2.1.1)) := by
    certify_cost
  exact checkedLoop (n := fun z : ℕ × ℕ => z.2)
    (body := fun _ z a => appendCell (a,z.1)) (.snd .arg)
    (.input mv (.frame (.appendCell (.scalar .index))))

theorem checkedRunStep (p : Formula F width) :
    Checked F (fun z : ℕ × E × Array ℕ => keep z.2.1 (runStep p z.1 z.2.1 z.2.2)) := by
  have mv : Move F (fun z : (ℕ × E × Array ℕ) × ℕ =>
      (z.1.2.1,(z.1.1,z.2),z.1.2.2)) := by certify_cost
  exact .bind (.input (.pair (.fst (.snd .arg)) (.fst .arg)) p.check)
    (.input mv (.frame (.output checkedRepeat .snd)))

theorem checkedRuns (len : Formula F count) (p : Formula F width) :
    Checked F (fun x => keep x (runs len p x)) := by
  have pre : Move F (fun z : ℕ × (E × ℕ) × Array ℕ =>
      (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
  have post : Move F (fun z : ℕ × E × Array ℕ => ((z.2.1,z.1),z.2.2)) := by certify_cost
  have step := Checked.output (.input pre (.frame (checkedRunStep p))) post
  have work := checkedLoop (n := fun z : E × ℕ => z.2) (body := fun i z => runStep p i z.1)
    (.snd .arg) step
  have fresh : Checked F (fun z : E × ℕ => keep z (newArray (Y := ℕ) ())) :=
    .input (.save .unit (.lit .unit ())) (.frame (.newArray (.scalar .index)))
  exact letKeep len.check (.pipe fresh (.output work (.split .fst .arg)))

end GMP.Near.Fixed
