import GMP.Time.Seek

/-!
# Reading and removing a live report

A pair of a presence flag and a scalar is used to return an optional
key. The underlying buffer is retained with the advanced cursor. The
bound charges every skipped key once and the final return once.
-/

namespace GMP.Cost.Seek

variable {F X K : Type}

abbrev Reply (X K : Type) := Cursor X K × Bool × K

def finish (d : K) (s : Cursor X K) : Run (Reply X K) :=
  bind (size s.1.2) (fun n =>
    bind (lt s.2 n) (fun b =>
      bind (read s.1.2 s.2 d) (fun k =>
        branch (ret b)
          (fun _ => bind (add s.2 1) (fun j => ret ((s.1,j),true,k)))
          (fun _ => ret (s,false,k)))))

def pop (test : X × K → Run Bool) (d : K) (s : Cursor X K) :=
  bind (run test d s) (finish d)

def key (z : Reply X K) : Option K := if z.2.1 then some z.2.2 else none

section Check

variable [Field F] [DecidableEq F]

theorem finish_checked (s : Scalar F K) (d : K) :
    Checked F (finish (X := X) d) := by
  let A := Cursor X K
  let B := A × ℕ
  let C := B × Bool
  let D := C × K
  let out : D → Run (Reply X K) := fun z =>
    branch (ret z.1.2)
      (fun _ => bind (add z.1.1.1.2 1) (fun j => ret ((z.1.1.1.1,j),true,z.2)))
      (fun _ => ret (z.1.1.1,false,z.2))
  let readOne : C → Run (Reply X K) := fun z =>
    bind (read z.1.1.1.2 z.1.1.2 d) (fun k => out (z,k))
  let checkOne : B → Run (Reply X K) := fun z =>
    bind (lt z.1.2 z.2) (fun b => readOne (z,b))
  apply Checked.bind (p := fun z : A => size z.1.2) (q := checkOne)
  · exact .size (.snd (.fst .arg))
  apply Checked.bind (p := fun z : B => lt z.1.2 z.2) (q := readOne)
  · exact .idx .lt (.snd (.fst .arg)) (.snd .arg)
  apply Checked.bind (p := fun z : C => read z.1.1.1.2 z.1.1.2 d) (q := out)
  · exact .read s (.snd (.fst (.fst (.fst .arg)))) (.snd (.fst (.fst .arg))) (.lit s d)
  apply Checked.branch (b := fun z : D => ret z.1.2)
    (p := fun z => bind (add z.1.1.1.2 1) (fun j => ret ((z.1.1.1.1,j),true,z.2)))
    (q := fun z => ret (z.1.1.1,false,z.2))
  · exact .value .bit (.snd (.fst .arg))
  · apply Checked.bind (p := fun z : D => add z.1.1.1.2 1)
      (q := fun z : D × ℕ => ret ((z.1.1.1.1.1,z.2),true,z.1.2))
    · exact .idx .add (.snd (.fst (.fst (.fst .arg)))) (.lit .index 1)
    have h : Move F (fun z : D × ℕ => (z.1.1.1.1.1,z.2)) :=
      .split (.comp .fst (.comp .fst (.comp .fst .fst))) .arg
    exact .value (h.attach (.pair .bit s) (.pair (.lit .bit true) (.snd (.fst .arg))))
  exact .value ((Move.comp .fst (.comp .fst .fst)).attach (.pair .bit s)
    (.pair (.lit .bit false) (.snd .arg)))

theorem pop_checked {test : X × K → Run Bool} (s : Scalar F K) (ok : Expr F test) (d : K) :
    Checked F (pop test d) :=
  .pipe (checked _ _ s ok) (finish_checked s d)

end Check

variable (test : X × K → Run Bool) (d : K) (x : X) (a : Array K)

theorem finish_spec (j : ℕ) :
    let z := finish d ((x,a),j)
    key z.1 = a[j]? ∧
    z.1.1 = ((x,a),if j < a.size then j+1 else j) ∧ z.2 ≤ 9 := by
  by_cases h : j < a.size
  · simp [finish,size,bind,branch,lt,ret,add,read,h,key]
  simp [finish,size,bind,branch,lt,ret,read,h,key]

theorem pop_spec {i : ℕ} (hi : i ≤ a.size) :
    let z := pop test d ((x,a),i)
    ∃ j, Found test d x a i j ∧ key z.1 = a[j]? ∧
      z.1.1 = ((x,a),if j < a.size then j+1 else j) ∧
      ∀ c, (∀ h < a.size, (guard test d x a h).2 ≤ c) →
        z.2 ≤ (j-i)*(c+9) + c+20 := by
  obtain ⟨same,found,charge⟩ := spec test d x a hi
  unfold pop
  simp only [bind_val,bind_cost]
  generalize run test d ((x,a),i) = z at *
  obtain ⟨⟨ctx,j⟩,cost⟩ := z
  change ctx = (x,a) at same
  subst ctx
  obtain ⟨hk,hs,hf⟩ := finish_spec d x a j
  refine ⟨j,found,hk,hs,?_⟩
  intro c h
  have := charge c h
  dsimp only at this ⊢
  omega

end GMP.Cost.Seek
