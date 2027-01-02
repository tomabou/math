import NR15.Flag.Tariff
import NR15.Run.Compile

/-! Select the common cap at runtime by counting the current live rows.
The same operation serves all parts of the tail. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {t : Digit.Stage F}
  {s : Digit.Frame F} {v : RankedGrid F} {b M h n : ℕ} {δ : ℝ}

def block (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  Tail.side h (t.read s).live.card
def period (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  Tail.cap h (t.read s).live.card

theorem Active.block_small (a : Active t s) (r : t.rows ≤ h*h) :
    block t s h ≤ 2*h := by
  have h₀ : 0 < h := Nat.pos_of_ne_zero fun e => by
    have := t.bounds.2.1
    rw [e] at r
    omega
  exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (by omega)

theorem paid_count (T : I → Digit.Stage F) (X : I → Digit.Frame F)
    {D : I → ℝ} (z : Budget D) (l : ∀ i, ((T i).rows:ℝ) ≤ D i) :
    Paid F (fun i => (T i).record (X i)) (fun i => ((T i).read (X i)).live.card) D := by
  let A := (Input F × Phase.TreeData) × Digit.Bare F
  have y := Fixed.var (F:=F) (X:=A)
  have w := Fixed.var (F:=F) (X:=A × ℕ)
  have c := (w.fst.snd.fst.fst.snd.get w.snd).ofBool
  have q := y.fst.fst.fst.fst.sumN c (fun i => (T i).record (X i)) z l
  exact q.congr (fun i => Forest.tally_eq (masks (t:=T i) (s:=X i)))

theorem select_period (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun x : ℕ × ℕ => (Tail.side x.1 x.2,Tail.cap x.1 x.2)) := by
  circuit

theorem paid_short {T : I → Digit.Stage F} {X : I → Digit.Frame F}
    {V : I → RankedGrid F} {H N : I → ℕ} (d : 0 < δ)
    (a : ∀ i, Active (T i) (X i))
    (r : ∀ i, (T i).rows ≤ H i * H i) (n : ∀ i, (T i).pairs + H i * H i ≤ N i)
    (g : ∀ i, Window.Stored (X i).1.2.2.1.1 (V i).1)
    (o : ∀ i, Window.Preferred (X i).1.2.2.1.1 (V i).2 (4*period (T i) (X i) (H i)+2)) :
    ∃ W : I → Grid F,
      (∀ i, Window.Stored (Motion.endAt (plan (T i) (X i) (period (T i) (X i) (H i)))) (W i)) ∧
      Paid F (fun i => (source (T i) (X i) (V i),H i))
        (fun i => output (T i) (X i) (period (T i) (X i) (H i)) (W i))
        (fun i => charge δ (H i) (N i) (block (T i) (X i) (H i))) := by
  let B i := block (T i) (X i) (H i)
  let Q i := period (T i) (X i) (H i)
  let D i := invoice δ (T i) (X i) (B i) (Q i)
  have w (i) : Board (T i) (X i) (B i) (Q i) (V i) :=
    ⟨a i,Nat.succ_pos _,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),g i,o i⟩
  have b : Budget D := fun i => Window.one .. 
  have m (i) : ((T i).rows:ℝ) ≤ D i :=
    (Window.room_work (job (T i) (X i))).1.trans (Window.work_le ..)
  have z := Paid.input (F:=F) (a:=fun i => (source (T i) (X i) (V i),H i)) (T:=D)
  have y := z.fst.fst.seq (paid_count T X b m)
  have p := (z.snd.pair y).thenFixed (select_period F) b
  obtain ⟨W,v,q⟩ := paid_pass d w
  exact ⟨W,v,((z.fst.pair p).seq q).mono
    (fun i => (w i).cost_bound (r i) (n i) ((a i).block_small (r i)) le_rfl d)⟩

end NR15.Flag.Consent

