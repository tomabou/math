import GMP.Greedy.Forest

/-! # Early-exit lookup and its logarithmic worst-case cost -/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode

def seek (a : Array ℕ) (_ : ℕ) (v : ℕ) : Run (ℕ × Bool) :=
  Cost.bind (Cost.read a v 0) fun w =>
  Cost.bind (Cost.eq w v) fun stop =>
  ret (w,stop)

def root (a : Array ℕ) (v : ℕ) : Run ℕ :=
  Cost.bind (size a) fun n => repeatUntil n (seek a) v

theorem seek_eq (a : Array ℕ) (i v : ℕ) :
    seek a i v = ((load a v,decide (load a v = v)),4) := rfl

variable {n : ℕ} {d : Cells} {c : Color n}

theorem Valid.climb (h : Valid c d) (r fuel i : ℕ) (v : Fin n)
    (enough : r ≤ fuel) (short : n < 2^r * weight d v) :
    let z := untilFrom (seek d.1) fuel i v.val
    z.1 = (c v).val ∧ z.2 ≤ 7*r := by
  induction r generalizing v fuel i with
  | zero =>
    rw [pow_zero,one_mul] at short
    exact (Nat.not_lt_of_le (h.bounded _) short).elim
  | succ r ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [untilFrom,seek_eq]
      by_cases e : c v = v
      · simp only [(h.root _ e).1,decide_true,ite_true,e]
        exact ⟨trivial,by omega⟩
      obtain ⟨w,parent,same,big⟩ := h.link v e
      have ne : w.val ≠ v.val := by
        intro eq
        rw [Fin.ext eq] at big
        have := h.positive v
        omega
      have next : n < 2^r * weight d w := by
        rw [pow_succ,mul_assoc] at short
        exact short.trans_le (Nat.mul_le_mul_left _ big)
      obtain ⟨result,cost⟩ := ih fuel (i+1) w (by omega) next
      simp only [parent,ne,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨result.trans (congrArg Fin.val same),by omega⟩

theorem log_width {n : ℕ} (hn : n ≠ 0) : Nat.log 2 n + 1 ≤ Time.width n := by
  rw [Time.width, Nat.mul_comm, ← Nat.log_mul_base (by decide : 1 < 2) hn]
  exact Nat.log_le_clog _ _

theorem Valid.root_spec (h : Valid c d) (v : Fin n) :
    (Greedy.root d.1 v.val).1 = (c v).val ∧
    (Greedy.root d.1 v.val).2 ≤ 2+7*Time.width n := by
  have hn : n ≠ 0 := v.pos.ne'
  have short : n < 2^(Nat.log 2 n + 1) * weight d v :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.le_mul_of_pos_right _ (h.positive v))
  obtain ⟨eq,cost⟩ := h.climb (Nat.log 2 n + 1) n 0 v (Nat.log_lt_self _ hn) short
  simp only [Greedy.root,Cost.bind,size,h.space,repeatUntil]
  exact ⟨eq,by have := log_width hn; omega⟩

section Syntax

variable {F E S : Type} [Field F] [DecidableEq F]

/-- Pair an updated state with an unchanged context, leaving the exit
flag at the top level for the interpreter. -/
def carried (e : E) (z : Run (S × Bool)) : Run ((E × S) × Bool) :=
  (((e,z.1.1),z.1.2),z.2)

theorem carry_until (body : ℕ → E → S → Run (S × Bool)) (n i : ℕ) (e : E) (s : S) :
    untilFrom (fun j (z : E × S) => carried z.1 (body j z.1 z.2)) n i (e,s) =
      keep e (untilFrom (fun j => body j e) n i s) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    rw [untilFrom,untilFrom]
    unfold carried at ih ⊢
    by_cases stop : (body i e s).1.2 = true
    · erw [ite_eq_left stop,ite_eq_left stop]
      rfl
    · erw [ite_eq_right stop,ite_eq_right stop,ih]
      rfl

theorem checkedUntil {bound : E → ℕ} {body : ℕ → E → S → Run (S × Bool)}
    (v : View F bound)
    (h : Checked F (fun z : ℕ × E × S => carried z.2.1 (body z.1 z.2.1 z.2.2))) :
    Checked F (fun z : E × S => keep z.1
      (repeatUntil (bound z.1) (fun i => body i z.1) z.2)) := by
  have run := Checked.repeatUntil (n := fun z : E × S => bound z.1) (.comp (.fst .arg) v) h
  have eq : (fun z : E × S =>
      repeatUntil (bound z.1) (fun i w => carried w.1 (body i w.1 w.2)) z) =
      fun z : E × S => keep z.1 (repeatUntil (bound z.1) (fun i => body i z.1) z.2) :=
    funext fun z => carry_until body (bound z.1) 0 z.1 z.2
  rw [← eq]
  exact run

theorem checkedSeek {a : E → Array ℕ} (v : View F a) :
    Checked F (fun z : ℕ × E × ℕ =>
      carried z.2.1 (seek (a z.2.1) z.1 z.2.2)) := by
  have loadExpr : Expr F (fun z : ℕ × E × ℕ => Cost.read (a z.2.1) z.2.2 0) :=
    .read .index (.comp (.fst (.snd .arg)) v) (.snd (.snd .arg)) (.lit .index 0)
  have thin : Move F (fun z : ((ℕ × E × ℕ) × ℕ) × Bool =>
      ((z.1.1.2.1,z.1.2),z.2)) :=
    .split (.split (.comp .snd .fst) .arg) .arg
  exact Checked.bind loadExpr (Checked.bind
    (.idx .eq (.snd .arg) (.snd (.snd (.fst .arg)))) (.value thin))

theorem checkedRoot {a : E → Array ℕ} {v : E → ℕ} (ha : View F a) (hv : View F v) :
    Checked F (fun z => keep z (root (a z) (v z))) := by
  unfold root
  apply letKeep
  · exact .size ha
  have code := checkedUntil (bound := fun z : E × ℕ => z.2)
    (body := fun i (z : E × ℕ) => seek (a z.1) i) (.snd .arg)
    (checkedSeek (.comp (.fst .arg) ha))
  exact Checked.input (.save .index (.comp (.fst .arg) hv))
    (Checked.output code (.split .fst .arg))

end Syntax
end GMP.Greedy
