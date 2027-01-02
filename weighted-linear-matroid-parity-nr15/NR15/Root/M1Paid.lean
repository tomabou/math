import NR15.Root.M1Result
import NR15.Root.Pulse

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

open DNS DNS.Spine
theorem Reached.length {I : Type} [Fintype I] [DecidableEq I] {K : Matrix I I F}
    {h : I → I} {S T U : Finset I} {c : I → F} {L : List (Section I F)}
    (v : Flag.Reached K h S c T L U) : L.length ≤ T.card := by
  induction v with
  | stop => simp
  | @head S T b L c p w k a ih =>
    have e : S \ b.axes ⊂ S := ⟨sdiff_subset,
      fun q => (mem_sdiff.mp (q (p c.atPin))).2 c.atPin⟩
    simpa only [List.length_cons] using Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (card_lt_card e))

abbrev Work (F : Type) := Address × MapData F
abbrev Mat (F : Type) := ((Work F × Mem Stack) × Mem F) × Stack

set_option maxHeartbeats 450000 in
theorem pay_render {J : Type} {q : J → Mat F} {T : J → ℝ} (d : Budget T)
    (h : ∀ i, ((q i).2.1:ℝ) ≤ T i) :
    Paid F q (fun i => render (q i).1.1.1.1 (q i).1.1.1.2 (q i).1.1.2 (q i).1.2 (q i).2) T := by
  let f := fun a : Mat F × ℕ =>
    sheets a.1.1.1.1.1 a.1.1.1.1.2 a.1.1.1.2 a.1.1.2 (a.1.2.2 a.2)
  have w := Fixed.var (F:=F) (X:=Mat F) |>.snd.fst
  exact (w.paid q d).pair (w.payTab
    (show Fixed F (fun _ : Mat F => (Stack.zero,false,0,fun _ : ℕ => (0:F))) by circuit)
    (show Fixed F f by unfold f; circuit) q d h)

set_option maxHeartbeats 450000 in
theorem pay_display {J : Type} {q : J → Work F} {T : J → ℝ} (d : Budget T)
    (a : ∀ i, ((q i).1.1.1:ℝ) ≤ T i)
    (b : ∀ i, ((ticks (q i).2+len (q i).2+1:ℕ):ℝ) ≤ T i)
    (h : ∀ i, ((order (q i).2).1:ℝ) ≤ T i) :
    Paid F q (fun i => display (q i).1 (q i).2) T := by
  have v := Fixed.var (F:=F) (X:=Work F)
  let f := fun z : (Work F × ℕ) × Mem Stack =>
    offer z.2 (whereIs z.1.1.1 z.1.1.2 (z.1.1.1.1.2 z.1.2)) (z.1.1.1.1.2 z.1.2)
  have y := DNS.payScan v.fst.fst.fst
    (show Fixed F (fun _ : Work F => fun _ : ℕ => Stack.zero) by circuit)
    (show Fixed F f by unfold f; circuit) d (a:=q) a
  have r := Stack.pay_spread
    (show Fixed F (fun z : Work F × ℕ => monic z.1.2 (z.1.1.2 z.2)) by circuit)
    v.fst.fst (show Fixed F (fun _ : Work F => fun _ : ℕ => (0:F)) by circuit) d (a:=q) a
  have w := Stack.paid_take q v.fst.fst
    (show Fixed F (fun z : Work F × ℕ => decide (rateAt z.1.2 (z.1.1.2 z.2) = 0)) by circuit) d a
  have o := (v.snd.paid q d).seq (paid_order d b)
  exact ((((Paid.input.pair y).pair r).pair o).seq (pay_render d h)).pair w

abbrev Request (F : Type) := Address × Data F
def answer (p : Request F) := display p.1 (steer p.2)

def Scan : Row (Request F) (Report F) := fun x y t =>
  1 ≤ t ∧ y = answer x ∧
  (x.1.1.1:ℝ) ≤ t ∧ (x.2.1.1+1:ℝ)*(x.2.1.2+1:ℝ) ≤ t ∧
  ((ticks (steer x.2)+len (steer x.2)+1:ℕ):ℝ) ≤ t ∧
  ((order (steer x.2)).1:ℝ) ≤ t

theorem pay_scan : Bill F (Scan (F:=F)) := by
  apply Bill.uniform
  intro J a b T d
  have q : Budget T := fun i => (d i).1
  have v := Fixed.var (F:=F) (X:=Request F)
  have h := v.snd.paid a q
  have y : Paid F a (fun i => steer (a i).2) T :=
    h.pair (h.seq (scan_paid _ q fun i => (d i).2.2.2.1))
  exact ((Paid.input.fst.pair y).seq (pay_display q (fun i => (d i).2.2.1)
    (fun i => (d i).2.2.2.2.1) (fun i => (d i).2.2.2.2.2))).congr
    fun i => (d i).2.1.symm

end M1
end NR15.Root.Flag
