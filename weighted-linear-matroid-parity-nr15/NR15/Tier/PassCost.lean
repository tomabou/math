import NR15.Tier.Decide

/-!
In particular, we never pay for a white-by-white dense table. The two
residual stages are read through their owner tables, by scalar programs.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Trim
open NR53 NR15.Tier.Stream
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ}

abbrev Arg (F : Type) := (ℕ × Mem ℤ) × (Mem ℕ × Mem ℕ) × Grid F × Ids

def atRow (X : Grid F) (a o : Mem ℕ) (i k : ℕ) :=
  let j := o (a i)-1
  if active X a i then X i k - (X i (a i) / X j (a i))*X j k else X i k

def prior (v : Arg F × Mem ℕ) := atRow v.1.2.2.1 v.1.2.1.1 v.2

def both (v : (Arg F × Mem ℕ) × Mem ℕ) := atRow (prior v.1) v.1.1.2.1.2 v.2

theorem first_fixed : Fixed F (fun z : ((Arg F × Mem ℕ) × ℕ) × ℕ => prior z.1.1 z.1.2 z.2) := by
  circuit

theorem both_fixed :
    Fixed F (fun z : (((Arg F × Mem ℕ) × Mem ℕ) × ℕ) × ℕ =>
      both z.1.1 z.2 (z.1.1.1.1.2.2.2.2 z.1.2)) := by circuit

variable (n : I → ℕ) (X : I → Grid F) (a b : I → Mem ℕ) (w : I → Mem ℤ)
  (c : I → Ids) (h : Budget T) (le : ∀ i, (n i:ℝ) ≤ T i)

def arg (i : I) : Arg F := ((n i,w i),(a i,b i),X i,c i)

include h le in
theorem paid_owner :
    Paid F (arg n X a b w c) (fun i => owner (X i) (a i) (w i) (n i)) T :=
  paid_scan Fixed.left.fst (Fixed.num 0).empty
    (show Fixed F (fun z : (Arg F × ℕ) × Mem ℕ =>
      update z.1.1.2.2.1 z.1.1.2.1.1 z.1.1.1.2 z.1.2 z.2) by circuit) _ h le

include h le in
theorem paid_second :
    Paid F (arg n X a b w c)
      (fun i => owner (reduced (X i) (a i) (w i) (n i)) (b i) (w i) (n i)) T := by
  apply (Paid.input.pair (paid_owner n X a b w c h le)).seq
  exact paid_scan Fixed.left.fst.fst (Fixed.num 0).empty
    (show Fixed F (fun z : ((Arg F × Mem ℕ) × ℕ) × Mem ℕ =>
      update (prior z.1.1) z.1.1.1.2.1.2 z.1.1.1.1.2 z.1.2 z.2) by circuit)
    _ h le

include h le in
theorem paid_compact (area : ∀ i,
    ((c i).1:ℝ) ≤ T i ∧ (n i:ℝ) ≤ T i ∧ ((c i).1:ℝ)*n i ≤ T i) :
    Paid F (arg n X a b w c) (fun i => compact (n i) (X i) (a i) (b i) (w i) (c i)) T := by
  apply ((Paid.input.pair (paid_owner n X a b w c h le)).pair
    (paid_second n X a b w c h le)).seq
  exact Fixed.payRect Fixed.left.fst.snd.snd.snd.fst Fixed.left.fst.fst.fst
    both_fixed _ h area

end NR15.Tier.Trim
