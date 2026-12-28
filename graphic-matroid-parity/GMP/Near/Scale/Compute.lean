import GMP.Near.Scale.Jump
import GMP.Outer.Powers

/-!
# Computing all partition parameters with scalar operations

The three exponents 4, 20, and 120 are compile-time constants.
The remaining exponent for the jump base is computed at run time.
-/

namespace GMP.Near.Scale

open GMP.Cost GMP.Reduction.ArrayCode GMP.Queries.Digit

def doubling (s : ℕ) := loop s (fun _ x => Cost.mul 2 x) 1

theorem checkedDoubling :
    Checked Bit (fun s => keep s (doubling s)) := by
  have it : Checked Bit (fun z : ℕ × ℕ × ℕ => keep z.2.1 (Cost.mul 2 z.2.2)) :=
    .input (.snd (X := ℕ)) (.frame (.observe (.idx .mul (.lit .index 2) .arg)))
  have sweep := checkedLoop (n := id)
    (body := fun _ _ s => Cost.mul 2 s) (F := Bit) (.arg) it
  have start : Move Bit (fun s : ℕ => (s,(1 : ℕ))) := by certify_cost
  exact .input start sweep

theorem doubling_eq (s : ℕ) : doubling s = (2^s,3*s+1) := by
  unfold doubling
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [loop_succ,ih]
    simp only [Cost.mul,pow_succ',Prod.mk.injEq,true_and]
    omega

abbrev Values := ℕ × ℕ × ℕ × ℕ

def compute (v : ℕ × ℕ) : Run Values :=
  Cost.bind (Outer.bits v.1) fun w =>
  Cost.bind (Outer.bits w) fun t =>
  Cost.bind (Cost.div t 32) fun i =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.bind (doubling j) fun D =>
  Cost.bind (Outer.power 4 D) fun D4 =>
  Cost.bind (Outer.power 120 v.2) fun b120 =>
  Cost.bind (Cost.mul b120 D4) fun G =>
  Cost.bind (Outer.power 20 v.2) fun p =>
  Cost.bind (Cost.div w 8) fun q =>
  Cost.bind (Cost.add q 1) fun s =>
  ret (D,G,p,s)

private theorem call {X Y Z E : Type} {p : X → Run Y} {q : X → Y → Run Z} {e : X → E}
    (h : Checked Bit (fun x => keep x (p x)))
    (k : Checked Bit (fun w : X × Y => keep (e w.1) (q w.1 w.2))) :
    Checked Bit (fun x => keep (e x) (Cost.bind (p x) (q x))) := Checked.pipe h k

theorem checkedCompute : Checked Bit (fun x => keep x (compute x)) := by
  unfold compute
  apply call (Outer.checkedBits (.fst .arg))
  apply call (Outer.checkedBits (.snd .arg))
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  apply call (Fixed.checkedRight checkedDoubling)
  apply letKeep
  · exact .input (.snd .arg) (Outer.exprPower 4)
  apply letKeep
  · exact .input (by certify_cost) (Outer.exprPower 120)
  apply letKeep
  · certify_cost
  apply letKeep
  · exact .input (by certify_cost) (Outer.exprPower 20)
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  exact .value (by certify_cost)

theorem compute_spec (n b : ℕ) :
    (compute (n,b)).1 = (jump n,period n b,b^20,chip n) ∧
    (compute (n,b)).2 ≤ 700+24*Time.width n := by
  obtain ⟨ew,pw⟩ := Outer.bits_spec n
  obtain ⟨et,pt⟩ := Outer.bits_spec (Time.width n)
  simp only [compute,Cost.bind,ew,et,Cost.mul,Cost.add,Cost.div,doubling_eq,Outer.power_eq,
    ret,jump,period,chip]
  refine ⟨trivial,?_⟩
  have := Outer.width_le (Time.width n)
  have := Outer.ticks_bound 4
  have := Outer.ticks_bound 120
  have := Outer.ticks_bound 20
  omega

end GMP.Near.Scale
