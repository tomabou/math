import GMP.Time.Checked

/-!
# An ordered buffer with a moving read cursor

Seek scans candidates from the current cursor and stops as soon as
one passes the read-only guard. A cursor at the array size means
exhaustion. Its charge depends on the traversed prefix, and hence
telescopes when old items are discarded.
-/

namespace GMP.Cost

variable {F X Y Z K : Type}

theorem Move.attach {p : X → Y} {v : X → Z} (m : Move F p)
    (s : Scalar F Z) (h : View F v) : Move F (fun x => (p x,v x)) :=
  .comp (.save s h) (.split m .arg)

abbrev Cursor (X K : Type) := (X × Array K) × ℕ

namespace Seek

abbrev State (X K : Type) := Cursor X K × ℕ

variable (test : X × K → Run Bool) (d : K)

def bump (s : State X K) : Run (State X K × Bool) :=
  bind (add s.1.2 1) (fun j => ret (((s.1.1,j),s.2),false))

def inspect (s : State X K) : Run (State X K × Bool) :=
  bind (read s.1.1.2 s.1.2 d) (fun z =>
    bind (test (s.1.1.1,z)) (fun b =>
      branch (ret b) (fun _ => ret (s,true)) (fun _ => bump s)))

def drive (s : State X K) : Run (Cursor X K) :=
  let z := repeatUntil s.2 (fun _ => inspect test d) s
  (z.1.1,z.2)

def run (s : Cursor X K) : Run (Cursor X K) :=
  bind (size s.1.2) (fun n => bind (sub n s.2) (fun l => drive test d (s,l)))

section Check

variable [Field F] [DecidableEq F]

theorem bump_checked : Checked F (bump (X := X) (K := K)) := by
  apply Checked.bind (p := fun s : State X K => add s.1.2 1)
    (q := fun t : State X K × ℕ => ret (((t.1.1.1,t.2),t.1.2),false))
  · exact .idx .add (.snd (.fst .arg)) (.lit .index 1)
  exact .value (((Move.comp .fst (Move.comp .fst .fst)).attach .index (.snd .arg)
    |>.attach .index (.snd (.fst .arg))).attach .bit (.lit .bit false))

theorem inspect_checked (s : Scalar F K) (ok : Expr F test) :
    Checked F (inspect test d) := by
  apply Checked.bind (p := fun t : State X K => read t.1.1.2 t.1.2 d)
    (q := fun u : State X K × K =>
      bind (test (u.1.1.1.1,u.2)) (fun b =>
        branch (ret b) (fun _ => ret (u.1,true)) (fun _ => bump u.1)))
  · exact .read s (.snd (.fst (.fst .arg))) (.snd (.fst .arg)) (.lit s d)
  apply Checked.bind (p := fun u : State X K × K => test (u.1.1.1.1,u.2))
    (q := fun v : (State X K × K) × Bool =>
      branch (ret v.2) (fun _ => ret (v.1.1,true)) (fun _ => bump v.1.1))
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg)) ok
  apply Checked.branch (b := fun v : (State X K × K) × Bool => ret v.2)
    (p := fun v => ret (v.1.1,true)) (q := fun v => bump v.1.1)
  · exact .value .bit (.snd .arg)
  · exact .value ((Move.comp .fst .fst).attach .bit (.lit .bit true))
  exact .input (.comp .fst .fst) bump_checked

theorem drive_checked (s : Scalar F K) (ok : Expr F test) :
    Checked F (drive test d) := by
  have one : Checked F (fun z : ℕ × State X K => inspect test d z.2) :=
    .input .snd (inspect_checked _ _ s ok)
  exact .output (.repeatUntil (.snd .arg) one) .fst

theorem checked (s : Scalar F K) (ok : Expr F test) :
    Checked F (run test d) := by
  apply Checked.bind (p := fun u : Cursor X K => size u.1.2)
    (q := fun v : Cursor X K × ℕ =>
      bind (sub v.2 v.1.2) (fun l => drive test d (v.1,l)))
  · exact .size (.snd (.fst .arg))
  apply Checked.bind (p := fun v : Cursor X K × ℕ => sub v.2 v.1.2)
    (q := fun t : (Cursor X K × ℕ) × ℕ => drive test d (t.1.1,t.2))
  · exact .idx .sub (.snd .arg) (.snd (.fst .arg))
  exact .input (.split .fst .arg) (drive_checked _ _ s ok)

def routine (s : Scalar F K) (ok : Expr F test) : Routine F (Cursor X K) (Cursor X K) :=
  ⟨run test d,checked _ _ s ok⟩

end Check


variable (x : X) (a : Array K)

def guard (i : ℕ) := test (x,a[i]?.getD d)

/-- Exact meaning of a stopped cursor. -/
structure Found (i j : ℕ) : Prop where
  start : i ≤ j
  bound : j ≤ a.size
  skipped : ∀ h, i ≤ h → h < j → (guard test d x a h).1 = false
  live : j < a.size → (guard test d x a j).1 = true

private theorem yes {i : ℕ} (h : (guard test d x a i).1 = true) (lim : ℕ) :
    inspect test d (((x,a),i),lim) =
      (((((x,a),i),lim),true),(guard test d x a i).2+4) := by
  unfold guard at *
  simp only [inspect,read,bind,branch,ret,h,ite_true,Prod.mk.injEq,true_and]
  omega

private theorem no {i : ℕ} (h : (guard test d x a i).1 = false) (lim : ℕ) :
    inspect test d (((x,a),i),lim) =
      (((((x,a),i+1),lim),false),(guard test d x a i).2+6) := by
  unfold guard at *
  simp only [inspect,read,bind,branch,ret,bump,add,h,Bool.false_eq_true,ite_false,
    Prod.mk.injEq,true_and]
  omega

private theorem drive_spec (n i k lim : ℕ) (len : i+n = a.size) :
    let z := untilFrom (fun _ => inspect test d) n k (((x,a),i),lim)
    z.1.1.1 = (x,a) ∧ Found test d x a i z.1.1.2 ∧
    ∀ c, (∀ h < a.size, (guard test d x a h).2 ≤ c) →
      z.2 ≤ (z.1.1.2-i)*(c+9) + c+6 := by
  induction n generalizing i k with
  | zero =>
    dsimp only [untilFrom]
    exact ⟨rfl,⟨le_rfl,by omega,fun _ _ _ => by omega,fun _ => by omega⟩,
      fun _ _ => by omega⟩
  | succ n ih =>
    have hi : i < a.size := by omega
    cases live : (guard test d x a i).1 with
    | true =>
      simp only [untilFrom,yes _ _ _ _ live,ite_true,true_and]
      refine ⟨⟨le_rfl,Nat.le_of_lt hi,fun _ _ _ => by omega,fun _ => live⟩,?_⟩
      intro c bounds
      have := bounds i hi
      omega
    | false =>
      obtain ⟨left,found,charge⟩ := ih (i+1) (k+1) (by omega)
      simp only [untilFrom,no _ _ _ _ live,Bool.false_eq_true,ite_false]
      refine ⟨left,⟨Nat.le_trans (Nat.le_succ _) found.start,found.bound,?_,found.live⟩,?_⟩
      · intro h lo lt
        rcases Nat.eq_or_lt_of_le lo with rfl | lt'
        · exact live
        exact found.skipped _ lt' lt
      · intro c bounds
        have h := charge c bounds
        have low := found.start
        have u := bounds i hi
        generalize (untilFrom (fun _ => inspect test d) n (k+1) (((x,a),i+1),lim)) = z at *
        rw [show z.1.1.2-i = z.1.1.2-(i+1)+1 by omega,Nat.succ_mul]
        omega

/-- Cost is proportional to the number of discarded entries plus one,
even if the buffer has a large unvisited suffix. -/
theorem spec {i : ℕ} (hi : i ≤ a.size) :
    let z := run test d ((x,a),i)
    z.1.1 = (x,a) ∧ Found test d x a i z.1.2 ∧
    ∀ c, (∀ h < a.size, (guard test d x a h).2 ≤ c) →
      z.2 ≤ (z.1.2-i)*(c+9) + c+10 := by
  obtain ⟨left,found,charge⟩ :=
    drive_spec test d x a (a.size-i) i 0 (a.size-i) (by omega)
  refine ⟨left,found,?_⟩
  intro c bounds
  have h := charge c bounds
  simp only [run,bind,size,sub,drive,repeatUntil]
  omega

end Seek
end GMP.Cost
