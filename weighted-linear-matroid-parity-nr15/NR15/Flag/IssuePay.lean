import NR15.Flag.IssueSel

/-! Stage compilation requires only a linear pass over the
principal list and the sparse exceptional outputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Issue
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type} {T : ι → ℝ}

variable {x : ι → Input F} {y : ι → View F}
    (u : Budget T)
    (h : ∀ i, ((head (x i)).1:ℝ) ≤ T i)
    (e : ∀ i, (Wires.len (sheet (x i)).1:ℝ) ≤ T i)
    (w₀ : ∀ i, ((Wires.outside (sheet (x i))).1:ℝ) ≤ T i)

include u h in
theorem paid_view : Paid F x (view ∘ x) T :=
  Paid.input.pair (Fixed.enumerate
    (show Fixed F (fun z : Input F => (head z).1) by circuit)
    (show Fixed F (fun z : Input F × ℕ => used z.1 z.2) by
      unfold used out named head sheet Wires.odd Wires.unit Wires.palette; circuit) x u h)

include u e in
theorem paid_fresh : Paid F x (fresh ∘ x) T :=
  (show Fixed F (fun z : Input F => Wires.len (sheet z).1) by circuit).payTab (Fixed.num 0)
    (show Fixed F (fun z : Input F × ℕ => z.1.2.2+z.2) by circuit) x u e

include u h e in
theorem paid_after : Paid F x (fun i => after (view (x i))) T := by
  let b := fun i => (view (x i),fresh (x i))
  apply ((paid_view u h).pair (paid_fresh u e)).seq
  exact pay_scatter (a:=b) Fixed.var.fst.snd.fst
    (show Fixed F (fun z : (View F × Mem ℕ) × ℕ => out z.1.1.1 (z.1.1.2.2 z.2)) by circuit)
    (show Fixed F (fun z : (View F × Mem ℕ) × ℕ => dst z.1.1 z.2) by circuit) Fixed.var.snd
    u (fun i => (Nat.cast_le.mpr (short _)).trans (h i))

include u in
theorem paid_prefix (b : ∀ i, ((y i).2.1:ℝ) ≤ T i) :
    Paid F y (fun i => ((names (y i), flags (y i)),ops (y i))) T := by
  have g := (show Fixed F (fun z : View F × ℕ => dst z.1 z.2) by circuit)
  have n := Fixed.var.snd.fst.payTab (Fixed.num 0) g y u b
  have p := pay_scatter Fixed.var.snd.fst g (Fixed.bit true)
    (show Fixed F (fun _ : View F => fun _ : ℕ => false) by circuit) u b
  have q := pay_scatter Fixed.var.snd.fst g
    (show Fixed F (fun z : View F × ℕ => Roster.op z.1.1.1 z.1.1.2.1 (z.1.2.2 z.2)) by
      apply Roster.op_cost <;> circuit)
    (show Fixed F (fun _ : View F => fun _ : ℕ => ((0:ℕ),(0:F))) by circuit) u b
  exact ((Paid.input.snd.fst.pair n).pair p).pair q

include u h e w₀ in
theorem paid_stage : Paid F x (stage ∘ x) T := by
  have t := (paid_view u h).seq (paid_prefix u (y:=view ∘ x)
    (fun i => (Nat.cast_le.mpr (short _)).trans (h i)))
  have q := (((show Fixed F (fun z : Input F => sheet z) by circuit).paid x u).pair
    (Paid.input.snd.fst.pair (paid_fresh u e))).seq (Roster.query_paid u w₀)
  exact t.fst.pair (t.snd.pair q)

end NR15.Flag.Issue
