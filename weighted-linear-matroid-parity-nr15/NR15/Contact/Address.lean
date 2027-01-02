import NR15.Contact.Ports

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

def afterBits (x : Flip.Request F) :=
  if (Flip.build x).2.1.1 = 0 then x.1.2.1 else (Flip.build x).2.2.1

theorem after_bits (y : Branched.Sheet F) :
    (sent y).2.1.1.2.1 = afterBits (feed y) := by
  change (Flip.run (instruction (normInput y).1)).2.1 = _
  rw [Flip.run,Flip.finish,afterBits]
  have eq : (Flip.build (instruction (normInput y).1)).2 = (Flip.build (feed y)).2 := rfl
  rw [eq]
  split <;> rfl

def header (y : Branched.Sheet F) := (sent y).1

theorem header_fixed : Fixed F (header (F:=F)) := by
  have t := Fixed.var (X:=Branched.Sheet F) (F:=F)
  have k := t.snd.fst
  have n := t.fst.fst.fst.fst.fst
  exact (n.fst.pair (k.fst.fst.pair k.fst.snd.fst)).pair
    (k.snd.fst.pair (t.fst.fst.fst.fst.snd.fst.pair k.snd.snd.snd.snd))

theorem after_paid (x : I → Flip.Request F) {T : I → ℝ} (b : Budget T)
    (l : ∀ i, ((x i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => afterBits (x i)) T := by
  have t := Fixed.var (X:=Flip.Packet F) (F:=F)
  exact (Flip.paid_build x b l).seq
    (((t.snd.fst.fst.eq (.num 0)).by_test t.fst.fst.snd.fst t.snd.snd.fst).paid _ b)

def handles (y : Branched.Sheet F) := (order (sent y),pos (sent y))

variable (Y : I → Branched.Sheet F) {T₀ : I → ℝ}
    (u₀ : Restart.Room (fun i => header (Y i)) T₀)
    (n₀ : ∀ i, ((Y i).2.1.1.2.2:ℝ) ≤ T₀ i)
    (m₀ : ∀ i, ((feed (Y i)).1.1:ℝ) ≤ T₀ i)
include u₀ n₀

theorem paid_feed : Paid F Y (fun i => feed (Y i)) T₀ := by
  have t := Paid.input (a:=Y) (F:=F) (T:=T₀)
  exact t.snd.snd.fst.pair (t.snd.fst.seq (paid_bits F _ u₀.budget u₀.p u₀.r n₀))

include m₀

theorem paid_handles : Paid F Y (fun i => handles (Y i)) T₀ := by
  let s := fun i => (header (Y i),(sent (Y i)).2.1.1.2.1)
  have q : Paid F Y s T₀ := (header_fixed.paid _ u₀.budget).pair
    (((paid_feed Y u₀ n₀).seq (after_paid _ u₀.budget m₀)).congr fun i => (after_bits _).symm)
  have a := q.seq (pay_ids s u₀)
  have c := q.seq (pay_labels s u₀)
  exact (a.fst.pair (c.snd.pair a.snd.fst)).pair a.snd.snd


end NR15.Contact
