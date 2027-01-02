import NR15.Tier.Cell
import NR15.Tier.PriceCost

/-! Both sparse label conversions scan at most the input list
and the black rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream Sparse SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T U : I → ℝ}

theorem charged_fixed : Fixed F (fun z : ((Hand F × Index) × ℕ) × ℤ =>
    z.2 + feeAt z.1.1.1 (z.1.1.2.2.1 z.1.2)) := by
  simp only [feeAt,two_mul]
  circuit

variable (x : I → Hand F) (L : I → Ids) (b : Budget T)
  (r : ∀ i, (↑(rows (x i)+(L i).1:ℕ):ℝ) ≤ T i)
include b r

theorem paid_bag : Paid F (fun i => (x i,L i))
    (fun i => add (pairs (x i)) nil (L i)) T := by
  let a := Paid.input (F:=F) (a:=fun i => (x i,L i)) (T:=T)
  have g (i) := (Nat.cast_le.mpr (Nat.le_add_left (L i).1 (rows (x i)))).trans (r i)
  exact ((a.fst.thenFixed (show Fixed F (fun z : Hand F => pairs z) by circuit) b).pair
    ((fixed_nil.paid _ b).pair a.snd)).seq (paid_add _ _ _ b g)

theorem paid_receipt : Paid F (fun i => (x i,L i))
    (fun i => receipt (x i) (L i)) T := by
  let a := Paid.input (F:=F) (a:=fun i => (x i,L i)) (T:=T)
  let f := fun i => (x i,(add (pairs (x i)) nil (L i)).1)
  have h (i) : ((f i).2.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Builder.add_size _ _).trans (Nat.le_add_left (L i).1 _))).trans (r i)
  apply (a.fst.pair (paid_bag x L b r).fst).seq
  exact (Paid.input.snd.fst.pair (Fixed.payTab Fixed.right.fst (Fixed.num 0)
    (show Fixed F (fun z : (Hand F × Index) × ℕ => idx z.1.1 (z.1.2.2.1 z.2)) by circuit)
    f b h)).pair (paid_scan Fixed.right.fst (Fixed.int 0) charged_fixed f b h)

abbrev Write (F : Type) := (Hand F × Ids) × Mem Bool

theorem paid_page : Paid F (fun i => (x i,L i))
    (fun i => page (rows (x i)) (pairs (x i)) (L i)) T := by
  let a := Paid.input (F:=F) (a:=fun i => (x i,L i)) (T:=T)
  have r₀ := a.pair (paid_bag x L b r).snd
  have r₁ : Fixed F (fun z : Write F => rows z.1.1+z.1.2.1) := by circuit
  have r₂ := r₀.seq (Fixed.payTab r₁ (Fixed.num 0)
    (show Fixed F (fun z : Write F × ℕ =>
      if z.2 < rows z.1.1.1 then
        (if z.1.2 (z.2/2) then rows z.1.1.1+pairs z.1.1.1 else z.2)
      else rows z.1.1.1+z.1.1.2.2 (z.2-rows z.1.1.1)) by circuit) _ b r)
  have q := a.fst.thenFixed (show Fixed F (fun z : Hand F => rows z+pairs z) by circuit) b
  have v := (q.pair ((fixed_nil.paid _ b).pair ((r₀.thenFixed r₁ b).pair r₂))).seq
    (paid_add _ _ _ b r)
  exact v.fst.fst.pair v.fst.snd.fst

end NR15.Tier.Deal
