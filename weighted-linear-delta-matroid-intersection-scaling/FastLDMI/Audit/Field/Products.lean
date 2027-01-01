import FastLDMI.Audit.Field.Resize

/-!
Exactly three input headers, the three scalar block dimensions, the
rank and the stored frame chain suffice. No accessible length depends on
an entry of either matrix.
-/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Program

set_option maxHeartbeats 400000
variable {F : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
  {D R : Nat → Prop} {m n k a b c r h : Nat}

theorem kernel_ok (da : D a) (db : D b) (dc : D c) (dr : D r)
    (ra : R a) (rb : R b) (rc : R c) (h : Nat) :
    supplied D R (power (F := F) a b c r h) := by
  induction h with
  | zero =>
    repeat' first | exact True.intro | constructor
  | succ h ih =>
    refine ⟨⟨?_,?_,dr,⟨?_,ih⟩⟩,?_⟩
    all_goals repeat' first | exact True.intro | constructor | assumption

theorem full_ok (w : Tables Int a b c r) (s : Stack a b c h) :
    supplied (heads m n k s r) (alphabet a b c r) (full (F := F) w m n k h) := by
  let D := heads m n k s r
  let R := alphabet a b c r
  have dm : D m := Or.inl rfl
  have dn : D n := Or.inr (Or.inl rfl)
  have dk : D k := Or.inr (Or.inr (Or.inl rfl))
  have ra : R a := Or.inl rfl
  have rb : R b := Or.inr (Or.inl rfl)
  have rc : R c := Or.inr (Or.inr (Or.inl rfl))
  have rr : R r := Or.inr (Or.inr (Or.inr rfl))
  have step {i : Nat} (z : R i) : D i := Or.inr (Or.inr (Or.inr (Or.inl z)))
  have last {i : Nat} (z : has s i) : D i := Or.inr (Or.inr (Or.inr (Or.inr z)))
  refine ⟨⟨pad_ok w dm dn dk ra rb rc rr,
    kernel_ok (step ra) (step rb) (step rc) (step rr) ra rb rc h⟩,?_⟩
  exact resize_ok (last (FieldCheck.rows s)) (last (FieldCheck.cols s)) dm dn True.intro

end FastLDMI.Audit.FieldCheck
