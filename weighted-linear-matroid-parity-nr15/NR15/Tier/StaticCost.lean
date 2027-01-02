import NR15.Tier.Rate

/-! Static block profile, inverse and lift, with every entry charged. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Elim
variable {I : Type*} {T : I → ℝ} {D n : I → ℕ} {F : Type}
  [Field F] [DecidableEq F] (r : Room D T) (pos : ∀ i, 0 < n i)
  (size : ∀ i, n i ≤ D i)

abbrev PivotArg (F : Type) := ℕ × Grid F
abbrev StaticArg (F : Type) := ℕ × Grid F × Mem Bool

include r pos size in
theorem Room.profile (Y : I → Grid F) :
    Paid F (fun i => (n i,Y i)) (fun i => pivotMask (n i) (Y i)) T := by
  let a := fun i => (n i,Y i)
  let p := Paid.input (F := F) (a := a) (T := T)
  have arg := (p.fst.pair (p.fst.pair p.fst)).pair p.snd
  have nle (i) := r.line i (size i)
  let A := fun i => eliminate (n i) (n i) (n i) (Y i)
  have s : Paid F a A T := arg.seq
    ((paid_eliminate (square_product F (1/8) (by norm_num)) (by norm_num) n n n Y
      pos (fun _ => le_rfl) (fun _ => le_rfl)).mono (fun i => r.work _ (size i) (size i)))
  have q := ((p.fst.pair p.fst).pair s.fst).seq
    (paid_slots F n n (fun i => (A i).1) r.budget nle)
  apply (p.fst.pair q.snd).seq
  exact Fixed.payTab Fixed.left (.bit false)
    (show Fixed F (fun x : (ℕ × Mem ℕ) × ℕ => decide (x.1.2 x.2 < x.1.1)) by circuit)
    _ r.budget nle

include r size in
theorem Room.masked (X : I → Grid F) (v : I → Mem Bool) :
    Paid F (fun i => (n i,X i,v i)) (fun i => mask (n i) (X i) (v i)) T := by
  exact Fixed.payRect Fixed.left Fixed.left
    (show Fixed F (fun z : (StaticArg F × ℕ) × ℕ =>
      if z.1.1.2.2 z.1.2 && z.1.1.2.2 z.2 then z.1.1.2.1 z.1.2 z.2 else 0) by circuit)
    _ r.budget (fun i => r.grid _ (size i) (size i))

include r pos size in
theorem Room.solve (X : I → Grid F) (v : I → Mem Bool)
    (twice : ∀ i, n i + n i ≤ D i) :
    Paid F (fun i => (n i,X i,v i)) (fun i => solver (n i) (X i) (v i)) T := by
  let a := fun i => (n i,X i,v i)
  let p := Paid.input (F := F) (a := a) (T := T)
  have left : Paid F a (fun i => extendBlock (n i) (X i) (v i)) T :=
    Fixed.payRect Fixed.left Fixed.left
      (show Fixed F (fun z : (StaticArg F × ℕ) × ℕ =>
        if z.1.1.2.2 z.1.2 then z.1.1.2.1 z.1.2 z.2 else if z.1.2 = z.2 then 1 else 0)
        by circuit)
      _ r.budget (fun i => r.grid _ (size i) (size i))
  have right : Paid F a (fun i => rightBlock (n i) (X i) (v i)) T :=
    Fixed.payRect Fixed.left Fixed.left
      (show Fixed F (fun z : (StaticArg F × ℕ) × ℕ =>
        if z.1.1.2.2 z.1.2 then z.1.1.2.1 z.1.2 z.2 else 0) by circuit)
      _ r.budget (fun i => r.grid _ (size i) (size i))
  have inv := ((p.fst.pair p.fst).pair (left.pair right)).seq
    ((Normalize.paid (ε := 1/8) (by norm_num) n n _ _ pos).mono
      (fun i => r.work _ (size i) (twice i)))
  apply (p.fst.pair inv.snd).seq
  exact Fixed.payRect Fixed.left Fixed.left
    (show Fixed F (fun z : (PivotArg F × ℕ) × ℕ =>
      (if z.1.2 = z.2 then 1 else 0) - z.1.1.2 z.1.2 z.2) by circuit)
    _ r.budget (fun i => r.grid _ (size i) (size i))

end NR15.Tier.Stream
