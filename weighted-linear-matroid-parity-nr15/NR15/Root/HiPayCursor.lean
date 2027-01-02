import NR15.Root.HiCursor
import NR53.Budget
import NR15.Run.Compile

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

theorem pay_collect (b : Budget T) (f : Paid F x A T) (u : Paid F x R T)
    (y : ∀ i, ((A i).1:ℝ) ≤ T i) :
    Paid F x (fun i => collect (named (A i)) (R i) (A i).1) T := by
  let D := Replace.Packet F × Mem ℕ
  let a := fun i => (A i,R i)
  have h : Fixed F (fun z : (D × ℕ) × Mem ℕ =>
      let j := named z.1.1.1 z.1.2
      if z.1.2 + 1 < z.1.1.2 j then store z.2 j (z.1.2+1) else z.2) := by
    unfold D
    dsimp only [named]
    circuit
  apply (f.pair u).seq
  exact Paid.loop (s:=fun i => collect (named (A i)) (R i)) (n:=fun i => (A i).1)
    b (U:=fun _ => 1) (fun _ => le_rfl) 1 (by simpa using y)
    (Paid.input.fst.fst) ((Fixed.num 0).empty.paid a b) (h.paid _ (fun _ => le_rfl))

theorem pay_progress (b : Budget T) (n : Paid F x N T) (v : Paid F x V T)
    (u : Paid F x R T) {S : I → Mem ℕ} (w : Paid F x S T)
    (y : ∀ i, (N i:ℝ) ≤ T i) (d : ℕ) :
    Paid F x (fun i => progress (N i) (V i) d (R i) (S i)) T := by
  have h : Fixed F (fun z : (ℕ × Cabinet F × Mem ℕ × Mem ℕ) × ℕ =>
      advance z.1.2.1 d z.1.2.2.1 z.1.2.2.2 z.2) := by
    unfold advance
    simp_rw [ite_and]
    dsimp only [Level.label,Level.depth]
    circuit
  exact (n.pair (v.pair (u.pair w))).seq (Fixed.left.payTab (.num 0) h _ b y)

theorem pay_cursor (b : Budget T) (n : Paid F x N T) (v : Paid F x V T) (f : Paid F x A T)
    (p : ∀ i, (N i:ℝ) ≤ T i) (y : ∀ i, ((A i).1:ℝ) ≤ T i) (d : ℕ) :
    Paid F x (fun i => cursor (N i) (V i) (A i) d) T := by
  induction d with
  | zero => exact f.thenFixed (show Fixed F (fun a : Replace.Packet F => fun _ : ℕ => a.1+1)
      by circuit) b
  | succ d ih => exact pay_progress b n v ih (pay_collect b f ih y) p d

theorem pay_pointer (b : Budget T) (n : Paid F x N T) (v : Paid F x V T) (f : Paid F x A T)
    (p : ∀ i, (N i:ℝ) ≤ T i) (y : ∀ i, ((A i).1:ℝ) ≤ T i) (d : ℕ) :
    Paid F x (fun i => pointer (N i) (V i) (A i) d) T :=
  pay_collect b f (pay_cursor b n v f p y d) y

end Logbook
end NR15.Root.High
