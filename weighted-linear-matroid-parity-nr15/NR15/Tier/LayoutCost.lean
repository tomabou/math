import NR15.Tier.Emit

/-! Direct materialization, charged to the same batch budget as the solve. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder.Layout
open NR53 NR15.Tier.Stream Compare

variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {D : I → ℕ}
  {y : I → Layout F}

def units (D : ℕ) := (D:ℝ)^(5/2:ℝ)

structure Fits (y : I → Layout F) (D : I → ℕ) : Prop where
  valid : ∀ i, (y i).batch.Valid
  span : ∀ i, (y i).batch.span ≤ D i
  block : ∀ i, (y i).b*(y i).b ≤ D i

def unpack (v : Job F) : Layout F := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

theorem pay_top :
    Fixed F (fun z : (Job F × ℕ) × ℕ => (unpack z.1.1).top z.1.2 z.2) := by
  dsimp only [top,unpack,d,decode,orig]
  circuit

theorem pay_entry :
    Fixed F (fun z : (Job F × ℕ) × ℕ =>
      (unpack z.1.1).top z.1.2 z.2 - (unpack z.1.1).top z.2 z.1.2) := by
  exact pay_top.sub ((show Fixed F (fun z : (Job F × ℕ) × ℕ =>
    ((z.1.1,z.2),z.1.2)) by circuit).seq pay_top)

namespace Fits
variable (r : Fits y D)
include r

omit [DecidableEq F] in
theorem n (i) : (y i).n ≤ D i := (y i).batch.span_n.trans (r.span i)

omit [DecidableEq F] in
theorem q (i) : (y i).q ≤ D i := (y i).batch.span_q.trans (r.span i)

omit [DecidableEq F] in
theorem area : Square D (fun i => units (D i)) := by
  have p (i) := (y i).qpos.trans_le (r.q i)
  refine ⟨p,fun i => ?_⟩
  rw [← sq,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Budget.of_nat p i) (by norm_num)

theorem size :
    Paid F (fun i => (y i).raw) (fun i => (y i).b) (fun i => units (D i)) := by
  let p := Paid.input (F := F) (a := fun i => (y i).raw) (T := fun i => units (D i))
  have d := p.snd.snd.fst.fst
  exact (d.seq (NR53.Ordinary.Route.SquareRoot.paid_sqrt F _ r.area.budget
    (fun i => r.area.line _ ((y i).square.trans (r.block i))))).thenFixed
      (Fixed.var.inc (Fixed.num 1)) r.area.budget

theorem side :
    Paid F (fun i => (y i).raw) (fun i => (y i).q) (fun i => units (D i)) :=
  (show Fixed F (fun z : Job F => rows z.1 + 2*(z.2.2.1.1+1)) by circuit).paid _ r.area.budget

theorem make :
    Paid F (fun i => (y i).raw) (fun i => (y i).batch.raw) (fun i => units (D i)) := by
  have h := r.area.budget
  let p := Paid.input (F := F) (a := fun i => (y i).raw) (T := fun i => units (D i))
  have dim : Fixed F (fun z : Job F => rows z.1 + 2*(z.2.2.1.1+1)) := by circuit
  have m := Fixed.payRect dim dim pay_entry (fun i => (y i).raw) h
    (fun i => r.area.grid _ (r.q i) (r.q i))
  have v := (p.pair r.size).seq (Fixed.grid Fixed.left.snd.fst
    (Fixed.right.times Fixed.right) (.bit false)
    (show Fixed F (fun z : ((Job F × ℕ) × ℕ) × ℕ =>
      (unpack z.1.1.1).bit z.1.2 z.2) by dsimp only [unpack,bit,d]; circuit) _ h
    (fun i => r.area.grid _ (r.n i) (r.block i)))
  have l := Fixed.grid Fixed.right.fst dim (.bit false)
    (show Fixed F (fun z : (Job F × ℕ) × ℕ =>
      (unpack z.1.1).active z.1.2 z.2) by dsimp only [unpack,active,keep,d]; circuit)
    (fun i => (y i).raw) h (fun i => r.area.grid _ (r.n i) (r.q i))
  exact (p.snd.fst.pair (r.side.pair r.size)).pair (m.pair (v.pair l))

theorem solve :
    Paid F (fun i => (y i).raw) (fun i => (y i).batch.output) (fun i => units (D i)) :=
  r.make.seq (Batch.paid_bounded _ _ r.valid r.span r.block)

theorem emit (a : I → Mem ℕ) :
    Paid F (fun i => ((y i).raw,a i)) (fun i => (y i).emit (a i))
      (fun i => units (D i)) := by
  let x := fun i => (((y i).raw,a i),(y i).batch.output)
  have h := r.area.budget
  apply (Paid.input.pair (Paid.input.fst.seq r.solve)).seq
  have p : Budget (fun i => ((y i).q:ℝ)) := Budget.of_nat (fun i => (y i).qpos)
  apply Paid.tabulate (n := fun i => (y i).n) (base := fun _ _ => (0:F))
    (f := fun i j => combine ((y i).send (a i)) (y i).batch.output j (y i).q)
    h p 1 (by simpa using fun i => (r.area.grid i (r.n i) (r.q i)).2.2)
    Paid.input.fst.fst.snd.fst ((Fixed.lit (0:F)).empty.paid _ h)
  let Arg := ((Job F × Mem ℕ) × Grid F) × ℕ
  exact paid_scan
    (show Fixed F (fun z : Arg => (unpack z.1.1.1).q) by dsimp only [unpack,Layout.q,d]; circuit)
    (Fixed.lit (0:F)).empty
    (show Fixed F (fun z : (Arg × ℕ) × Mem F =>
      let k := (unpack z.1.1.1.1.1).send z.1.1.1.1.2 z.1.2
      store z.2 k (z.2 k+z.1.1.1.2 z.1.2 z.1.1.2)) by dsimp only [unpack,send,sendCol,decode,orig,d]; circuit)
    (fun j : Tick (fun i => (y i).n) => (x j.1,j.2.val))
    (fun j => p j.1) (fun _ => le_rfl)

end Fits
end NR15.Tier.Builder.Layout
