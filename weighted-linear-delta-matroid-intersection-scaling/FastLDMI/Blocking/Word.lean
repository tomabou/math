import FastLDMI.Blocking.Propagation

/-!
Physical output words with at most two nonzero coordinates. The sign
convention makes the linear test exactly the form consumed by the sparse
equation selector. The ordered arguments of blend are the coefficients
and vectors of the two terms in a difference.
-/

namespace FastLDMI.Blocking
open LDMI Finset

abbrev Word (X K : Type) := Option (Sparse.Equation X K)

namespace Word
variable {X E K : Type} [Field K]

def single (x : X) (a : K) : Word X K := some ((x,a),x,0)

def scale (a : K) (v : Word X K) : Word X K :=
  v.map (fun p => ((p.1.1,a*p.1.2),p.2.1,a*p.2.2))

def blend (a : K) (v : Word X K) (b : K) (w : Word X K) : Word X K :=
  match v,w with
  | none,_ => scale (-b) w
  | some _,none => scale a v
  | some p,some q => some ((p.1.1,a*p.1.2),q.1.1,b*q.1.2)

def Simple (v : Word X K) := ∀ p, v = some p → p.2.2 = 0
def Compatible (v w : Word X K) := v = none ∨ w = none ∨ (Simple v ∧ Simple w)

variable {v w : Word X K}

theorem single_simple (x : X) (a : K) : Simple (single x a) := fun p e => by cases e; rfl

theorem Compatible.symm (h : Compatible v w) : Compatible w v := by
  unfold Compatible at *
  tauto

variable [DecidableEq X]

def decode : Word X K → X → K
  | none => 0
  | some p => fun i => p.1.2 * basis p.1.1 i - p.2.2 * basis p.2.1 i

@[simp] theorem decode_single (x : X) (a : K) (i : X) :
    decode (single x a) i = a * basis x i := by simp [single,decode]

theorem decode_scale (a : K) (v : Word X K) (i : X) :
    decode (scale a v) i = a * decode v i := by
  cases v <;> simp [scale,decode,mul_sub,mul_assoc]

theorem decode_blend (a b : K) (h : Compatible v w) :
    decode (blend a v b w) = fun i => a * decode v i - b * decode w i := by
  funext i
  cases v with
  | none => rw [blend,decode_scale]; simp [decode]
  | some p =>
    cases w with
    | none => rw [blend,decode_scale]; simp [decode]
    | some q =>
      obtain ⟨u,d⟩ := (h.resolve_left (by simp)).resolve_left (by simp)
      simp [blend,decode,u p rfl,d q rfl,mul_assoc]

variable [Fintype X]

theorem test_decode (q : Sparse.Encode E X K) (e : E) (z : X → K) :
    test z (decode (q e)) = Sparse.form q e z := by
  cases g : q e with
  | none => simp [decode,test,Sparse.form,g]
  | some p => simp [Sparse.form,g,Sparse.eval,test,decode,mul_sub,sum_sub_distrib,basis,mul_comm]

theorem test_blend (a b : K) (h : Compatible v w) (z : X → K) :
    test z (decode (blend a v b w)) = a*test z (decode v) - b*test z (decode w) := by
  rw [decode_blend _ _ h]
  simp only [test,mul_sub,sum_sub_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm ..

def kernel (A : Mat X K) (v w : Word X K) : K :=
  match v,w with
  | some p,some q =>
    p.1.2 * (A p.1.1 q.1.1 * q.1.2 - A p.1.1 q.2.1 * q.2.2) -
    p.2.2 * (A p.2.1 q.1.1 * q.1.2 - A p.2.1 q.2.1 * q.2.2)
  | _,_ => 0

theorem mv_word (A : Mat X K) (p : Sparse.Equation X K) (x : X) :
    mv A (decode (some p)) x =
      A x p.1.1 * p.1.2 - A x p.2.1 * p.2.2 := by
  simp [mv,decode,basis,mul_sub,sum_sub_distrib]

theorem kernel_correct (A : Mat X K) (v w : Word X K) :
    kernel A v w = contact A (decode v) (decode w) := by
  cases v with
  | none => simp [kernel,decode,contact_zero_left]
  | some p =>
    cases w with
    | none => simp [kernel,decode,contact_zero_right]
    | some q =>
      simp only [contact,mv_word]
      simp [kernel,decode,basis,sub_mul,sum_sub_distrib]

theorem local_form (q : Sparse.Encode E X K) (e : E) {S : Finset X}
    (h : Supp S (decode (q e))) : Sparse.Local (Sparse.form q) S e := by
  intro x y z
  rw [← test_decode,← test_decode]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [z i hi]
  simp [h i hi]

end Word
end FastLDMI.Blocking
