import FastLDMI.Audit.Field.Source

/-! All packs in an invocation of the coefficient generator have fixed
lengths. Numerical values are made by the paid scalar code. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Program

variable {F A : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
  {D R : Nat → Prop} {m n r a b c : Nat}

theorem nat_ok (k : Nat) : supplied D R (natural (F := F) (A := A) k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨⟨ih,True.intro⟩,True.intro⟩

theorem int_ok (k : Int) : supplied D R (integer (F := F) (A := A) k) := by
  cases k with
  | ofNat k => exact nat_ok k
  | negSucc k => exact ⟨⟨True.intro,nat_ok _⟩,True.intro⟩

theorem tensor_ok (rm : R m) (rn : R n) (rr : R r) (w : Tensor Int r m n) :
    supplied D R (coefficients (F := F) (A := A) w) :=
  ⟨rr,fun _ => ⟨rm,fun _ => ⟨rn,fun _ => int_ok _⟩⟩⟩

theorem load_ok (ra : R a) (rb : R b) (rc : R c) (rr : R r) (w : Tables Int a b c r) :
    supplied D R (load (F := F) (A := A) w) :=
  ⟨tensor_ok ra rc rr _,tensor_ok rc rb rr _,tensor_ok ra rb rr _⟩

end FastLDMI.Audit.FieldCheck
