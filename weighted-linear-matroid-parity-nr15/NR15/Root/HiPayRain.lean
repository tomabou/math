import NR15.Root.HiRain
import NR15.Root.HiPayCursor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill NR53.Phys.Bands
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → X} {T : I → ℝ} {N H : I → ℕ}
  {V : I → Cabinet F} {A B : I → Replace.Packet F}
  {R : I → Mem ℕ} {G : I → Grid F}

structure Volume (T : I → ℝ) (N H : I → ℕ) (B : I → Replace.Packet F) : Prop where
  room : ∀ i, (((H i+1:ℕ):ℝ) * ((N i+1:ℕ):ℝ)) ≤ T i
  pile : ∀ i, ((B i).1:ℝ) ≤ T i

namespace Volume
variable (w : Volume T N H B)
include w

theorem space (i : I) :
    ((H i+1:ℕ):ℝ) ≤ T i ∧ ((N i+1:ℕ):ℝ) ≤ T i ∧
      (((H i+1:ℕ):ℝ) * ((N i+1:ℕ):ℝ)) ≤ T i :=
  box_le (Nat.succ_pos _) (Nat.succ_pos _) le_rfl le_rfl (w.room i)

theorem budget : Budget T :=
  fun i => (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans (w.space i).2.1

theorem span (i : I) : (N i:ℝ) ≤ T i :=
  (Nat.cast_le.mpr (Nat.le_succ _)).trans (w.space i).2.1

variable (n : Paid F x N T) (h : Paid F x H T) (v : Paid F x V T)
    (a : Paid F x A T) (b : Paid F x B T)
include n

set_option maxHeartbeats 1100000 in
theorem column_paid (v : Paid F x V T) (a : Paid F x A T) (b : Paid F x B T)
    (d : ℕ) (l : F) :
    Paid F x (fun i => column (N i) (V i) (A i) (B i) d l) T := by
  have q := pay_pointer w.budget n v b w.span w.pile d
  have r : Fixed F (fun z : (ℕ × Cabinet F × Replace.Packet F × Mem ℕ) × ℕ =>
      look z.1.2.1 z.1.2.2.1 z.1.2.2.2 d l z.2) := by
    dsimp only [look,contact,named,Level.label,Level.depth,NR15.Cedar.item]
    circuit
  exact (n.pair (v.pair (a.pair q))).seq
    (Fixed.left.payTab ((Fixed.num 0).pair (.lit 0)) r _ w.budget w.span)

include h

theorem paint_paid {U : I → Coefs F} (g : Paid F x G T) (q : Paid F x U T) :
    Paid F x (fun i => paint (N i) (H i) (G i) (U i)) T := by
  have r : Fixed F (fun z : ((ℕ × ℕ × Grid F × Coefs F) × ℕ) × ℕ =>
      four z.1.1.2.2.1 z.1.1.2.2.2 z.1.2 z.2) := by dsimp only [four];circuit
  have e := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F × Coefs F)
  exact (h.pair (n.pair (g.pair q))).seq
    ((e.fst.inc (.num 1)).payRect (e.snd.fst.inc (.num 1)) r _ w.budget w.space)

theorem final_paid {C : I → Mem F} (g : Paid F x G T) (q : Paid F x C T) :
    Paid F x (fun i => finalTable (N i) (H i) (G i) (C i)) T := by
  have r : Fixed F (fun z : ((ℕ × ℕ × Grid F × Mem F) × ℕ) × ℕ =>
      stripe z.1.1.2.2.1 z.1.1.2.2.2 z.1.2 z.2) := by unfold stripe;simp_rw [ite_and];circuit
  have e := Fixed.var (F:=F) (X:=ℕ × ℕ × Grid F × Mem F)
  exact (h.pair (n.pair (g.pair q))).seq
    ((e.fst.inc (.num 1)).payRect (e.snd.fst.inc (.num 1)) r _ w.budget w.space)

include v b

theorem pay_up (a : Paid F x A T) (g : Paid F x G T) (d : ℕ) :
    Paid F x (fun i => upward (N i) (H i) (V i) (A i) (B i) (G i) d) T := by
  induction d with
  | zero => exact g
  | succ d ih => exact w.paint_paid n h ih (w.column_paid n v a b d 1)

theorem pay_down (g : Paid F x G T) (d : ℕ) :
    Paid F x (fun i => downward (N i) (H i) (V i) (B i) d (G i)) T := by
  induction d generalizing G with
  | zero => exact g
  | succ d ih => exact ih (w.paint_paid n h g (w.column_paid n v b b d (-1)))

theorem pay_shade (a : Paid F x A T) (g : Paid F x G T) {C : I → Mem F} (q : Paid F x C T) :
    Paid F x (fun i => shade (N i) (H i) (V i) (A i) (B i) (G i) (C i)) T :=
  w.final_paid n h (w.pay_down n h v b (w.pay_up n h v b a g 6) 6) q

end Volume
end Logbook
end NR15.Root.High
