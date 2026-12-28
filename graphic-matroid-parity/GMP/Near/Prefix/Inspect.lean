import GMP.Near.Prefix.Loop

/-!
# Inspecting a list from its saved cursor
-/

namespace GMP.Near.Prefix

open GMP.Cluster GMP.Cost GMP.Queries.Digit

variable {E : Type}

def inspect (b : Backend E) (v : E × Cursor) : Run (State E) :=
  Cost.bind (Cost.sub v.2.2.2 v.2.1) fun l =>
  Cost.bind (Cost.sub v.2.2.2 v.2.2.1) fun r =>
  Cost.bind (Cost.add l r) fun rem =>
  Cost.bind (Cost.add rem 2) fun n =>
  repeatUntil n (fun _ => step b) (v.1,phase v.2 0)

theorem checkedInspect (b : Backend E) : Checked Bit (inspect b) := by
  have post : Move Bit (fun z : ℕ × Reply E => ((z.1,z.2.1),z.2.2)) := by certify_cost
  have loop := Greedy.checkedUntil (bound := fun n : ℕ => n)
    (body := fun _ _ => step b) (F := Bit) .arg
    (.output (.input .snd (.frame (checkedStep b))) post)
  have mv : Move Bit (fun z : ((((E × Cursor) × ℕ) × ℕ) × ℕ) × ℕ =>
      (z.2,z.1.1.1.1.1,phase z.1.1.1.1.2 0)) := by
    unfold phase
    certify_cost
  exact .bind (.idx .sub (.snd (.snd (.snd .arg))) (.fst (.snd .arg)))
    (.bind (.idx .sub (.snd (.snd (.snd (.fst .arg)))) (.fst (.snd (.snd (.fst .arg)))))
      (.bind (.idx .add (.snd (.fst .arg)) (.snd .arg))
        (.bind (.idx .add (.snd .arg) (.lit .index 2))
          (.input mv (.output loop .snd)))))

variable {b : Backend E} {M N C : ℕ} {W : World E} {e : E} {v : Span} {c : Cursor}

theorem inspect_spec (bd : Bound b M N) (laws : Laws b W C) (ok : W.valid e)
    (sv : Saved W v c) :
    let z := inspect b (e,c)
    let A := M+N+C+8
    W.valid z.1.1 ∧ Saved W v z.1.2.1 ∧ Describes W.color (W.Inside v) z.1.2.2 ∧
      z.2+W.bank z.1.1+A*credit z.1.2.1 ≤ W.bank e+A*credit c+2*A+8 := by
  have h : Running W v (e,phase c 0) :=
    ⟨ok,sv,fun x eq => (Nat.succ_ne_zero x eq.symm).elim⟩
  have lt : left (e,phase c 0) < credit c+2 := Nat.lt_succ_self _
  obtain ⟨valid,saved,desc,pay⟩ := loop_spec bd laws h _ 0 lt
  have eq : inspect b (e,c) =
      let z := untilFrom (fun _ => step b) (credit c+2) 0 (e,phase c 0)
      (z.1,1+(1+(1+(1+z.2+1)+1)+1)+1) := rfl
  rw [eq]
  refine ⟨valid,saved,desc,?_⟩
  rw [show left (e,phase c 0) = credit c+1 from rfl] at pay
  simp only [Nat.mul_add,Nat.mul_one] at pay ⊢
  omega

end GMP.Near.Prefix
