import NR53.TieLabMidMoveFormer
import NR53.TieLabMidReaderRooms
import NR53.TieLabMidTrialEntry
import NR53.TieLabMidReceiptPress
import NR53.TieLabMidPages
import NR53.TieLabFeedHandoff
import NR53.UncutResetFinish
import NR53.FrameRunApply

/-! Reconstruct the old trial coefficients using the already charged compact reader. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Front Phys Phys.Reader Branched Ordinary Phase

section
open Postorder Postorder.Split Postorder.Split.Pages.Compressed
open Contacts.Remap NR53.Repair.Actual.Forest Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {z : I → Cabinet F} {x : I → Tableau F} {m : I → ℕ} {U : I → ℝ}
  {δ : ℝ} {n d p : ℕ} {y : Cabinet F} {b : Tableau F}

theorem paid_incoming (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i))
    (l : ∀ i, Pencil.turnCost (m i) (incoming (m i) (z i) (x i)).1.2 ≤ U i) :
    Paid F (fun i => (z i,x i)) (fun i => incoming (m i) (z i) (x i)) U := by
  let a := fun i => operand (m i) (z i) (x i)
  let M := fun i => (z i).2
  let H := fun i => Roll.depth (Roll.layer (z i))
  let b := fun i => packetStart (a i)
  have p := paid_thin g t
  have c (i) : 0 ≤ finalBill δ (a i).2 (Bands.rowSet (a i).2.width (a i).1).card 0 := by
    apply le_trans _ (package (g i).valid h).2.2
    exact zero_le_one.trans (bill_budget ..)
  have u := p.snd.seq ((paid_layout h a (fun _ => []) (fun i => (g i).valid)).mono
    (U:=U) (fun i => (le_add_of_nonneg_right (c i)).trans
      (((fit_bill (g i).valid h (H i)).1).trans (t i).entry)))
  have y := paid_samples (fun i => (M i,b i)) H (fun i => (g i).limit)
  have v := (Paid.input.fst.snd.pair u).seq
    (y.mono (fun i => ((fit_bill (g i).valid h (H i)).2).trans (t i).entry))
  exact (u.pair v).seq ((Transit.paid_priorRows _).mono l)

theorem paid_pressed (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i)) :
    Paid F (fun i => (z i,x i)) (fun i => pressed (m i) (z i) (x i)) U := paid_pages h g t

/-! Both the original and the repaired pivot partitions fit one common rectangle. -/
section
variable {q R : ℕ}

theorem turn_le_bill (n R q : ℕ) :
    Pencil.turnCost n q ≤ Transit.bill n R q := by
  unfold Transit.bill Pencil.turnCost
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by simp)) (by positivity)

def migration (n R d : ℕ) := Transit.bill n R (6*d+2)

theorem migration_le (h : q ≤ 6*d+2) :
    Transit.bill n R q ≤ migration n R d := by
  unfold migration Transit.bill
  exact mul_le_mul_of_nonneg_right (by gcongr)
    (zero_le_one.trans (Pencil.turn_pos _ _))

theorem ReadShape.old_bill (b₀ : ReadShape n d y b)
    (g : ReaderReady n y (prior n y b).1 (prior n y b).2) (R : ℕ) :
    Transit.bill n R (incoming n y b).1.2 ≤ migration n R d := by
  have h : (incoming n y b).1.2 ≤ 4*(Bands.rowSet n b.1.2.1).card+2 :=
    Transit.former_count g.valid y.2
  rw [b₀.rows] at h
  exact migration_le (by omega)

end

/-! Carry every saved probe across the complete lower solve. -/
section
variable {r₀ d₀ : I → ℕ} {p₀ : I → Splice.Strip F}
  {S : I → Sparse.Diagonal F} {V : I → Grid F}

theorem paid_migration (h : 0 < δ) (g : ∀ i, ReaderReady (m i) (z i)
      (prior (m i) (z i) (x i)).1 (prior (m i) (z i) (x i)).2)
    (b : ∀ i, ReadShape (m i) (d₀ i) (z i) (x i))
    (w : ∀ i, (p₀ i).2.1.1 ≤ 6*d₀ i)
    (t : ∀ i, ReadBill δ (m i) (z i) (x i) (U i))
    (l : ∀ i, migration (m i) (r₀ i) (d₀ i) ≤ U i) :
    Paid F (fun i => ((m i,r₀ i),((z i,x i),p₀ i),S i,V i))
      (fun i => Transit.transfer (r₀ i) (incoming (m i) (z i) (x i))
        (Transit.future (m i) (p₀ i)) (S i) (V i)) U := by
  let a := fun i => ((m i,r₀ i),((z i,x i),p₀ i),S i,V i)
  have q := Paid.input (F:=F) (a:=a) (T:=U)
  have o := fun i => ((b i).old_bill (g i) (r₀ i)).trans (l i)
  have y (i) : Transit.bill (m i) (r₀ i) (p₀ i).2.1.1 ≤ U i :=
    (migration_le ((w i).trans (Nat.le_add_right _ _))).trans (l i)
  have u := q.snd.fst.fst.seq
    (paid_incoming h g t (fun i => (turn_le_bill ..).trans (o i)))
  have v := (q.fst.fst.pair q.snd.fst.snd).seq
    ((Transit.paid_future _).mono (fun i => (turn_le_bill ..).trans (y i)))
  exact ((q.fst.snd.pair (u.pair v)).pair q.snd.snd).seq (Transit.paid_transfer _ o y)

end

end

/-! The same indexed intervals recover the full uncleaned cut archive. -/
section
open Postorder Postorder.Split Contacts.Remap NR53.Repair.Actual.Forest
open Branched.Rescan.Renew Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {n d p R : ℕ} {labels : Mem ℕ} {out : Raise.Done F}
  {U : I → ℝ} {Q : I → ℕ} {δ t : ℝ}
  {m j : I → ℕ} {o : I → Raise.Done F} {l : I → Mem ℕ}
  {r₀ : I → ℕ} {V : I → Grid F}

def formToRead (n d : ℕ) (out : Raise.Done F) : Runs.Short.Issue F :=
  (clip n d out.1 out.2.1,out.2.2)

def indexes (n d : ℕ) (out : Raise.Done F) :=
  Fast.spans (clip n d out.1 out.2.1) out.2.2.1 out.2.2.2

def stations (n d : ℕ) (labels : Mem ℕ) (out : Raise.Done F) : Fast.Input F :=
  (folio n d labels out,indexes n d out)

def FormReady (n d : ℕ) (out : Raise.Done F) :=
  Runs.Short.Sound (clip n d out.1 out.2.1) out.2.2.1 out.2.2.2

theorem FormReady.good (g : FormReady n d out) (labels : Mem ℕ) :
    Fast.Good (folio n d labels out) (indexes n d out) := by
  let a : Restart.Copy F := (clip n d out.1 out.2.1,
    ((fun _ => 0),labels,fun _ => 0),fun _ => 0)
  have v := Fast.source (y:=a) g
  exact ⟨v.partition,v.inside,v.live,v.hit⟩

/-! The rectangle and both run tables fit inside the reconstruction charge. -/
section

def FormRate (δ : ℝ) (n d : ℕ) (out : Raise.Done F) (u : ℝ) :=
  Restart.reconstruction (9/4+δ) (clip n d out.1 out.2.1) out.2.2.1 ≤ u

namespace FormRate
variable (h : 0 < δ) (f : FormRate δ n d out t)
include h f

theorem blocks :
    Runs.Short.cost (9/4+δ) (clip n d out.1 out.2.1) out.2.2.1 ≤ t :=
  (Restart.room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) _ _).1.trans f

theorem tape :
    Runs.Short.tapeTime (clip n d out.1 out.2.1) out.2.2.1 ≤ t :=
  (Restart.room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) _ _).2.1.trans f

theorem timing (labels : Mem ℕ) : Fast.timing (stations n d labels out) ≤ t := by
  let a : Restart.Copy F := (clip n d out.1 out.2.1,
    ((fun _ => 0),labels,fun _ => 0),fun _ => 0)
  exact (Fast.time_le (a,out.2.2)).trans
    ((Runs.Short.tape_room _ _).2.1.trans (f.tape h))

theorem min : 1 ≤ t :=
  (Restart.room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) _ _).2.2.2.trans f

theorem width : (n:ℝ) ≤ t := by
  have z := f.timing h (fun _ => 0)
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((Fast.time_room _).2.1.trans z)

theorem wall : Contacts.Remap.bill (9/4+δ)
      (Runs.fold (clip n d out.1 out.2.1).order out.2.2.1) ≤ t :=
  (le_add_of_nonneg_left (zero_le_one.trans (Runs.Short.grid_pos ..))).trans (f.blocks h)

end FormRate

end

/-! Create the actual identity shrink and the physical file header. -/
abbrev Preparing (F : Type) := (ℕ × ℕ) × Mem ℕ × Raise.Done F

theorem fixed_page {i j : X → ℕ} {l : X → Mem ℕ} {f : X → Mem ℤ}
    {κ : X → Replace.Packet F} {b : X → Mem (Grid F)}
    (h : Fixed F i) (g : Fixed F j) (w : Fixed F l) (y : Fixed F f)
    (a : Fixed F κ) (u : Fixed F b) :
    Fixed F (fun x => page (i x) (j x) (l x) (f x) (κ x) (b x)) := by
  have t := h.pair ((Fixed.bit false).empty.pair (Fixed.lit 0).empty.empty)
  exact ((g.pair ((t.pair y).pair a)).pair u).pair w

theorem paid_form (h : 0 < δ) (f : ∀ i, FormRate δ (m i) (j i) (o i) (U i)) :
    Paid F (fun i => ((m i,j i),o i)) (fun i => formToRead (m i) (j i) (o i)) U := by
  let z := fun i => ((m i,j i),o i)
  have p := Fixed.var (F:=F) (X:=(ℕ × ℕ) × Raise.Done F)
  have x := p.fst.fst.payTab (.num 0) Fixed.right z (fun i => (f i).min h)
    (fun i => (f i).width h)
  have q := Paid.input (F:=F) (a:=z) (T:=U)
  exact ((q.fst.pair (x.pair x)).pair (q.snd.fst.pair q.snd.snd.fst)).pair q.snd.snd.snd

/-! Build old slots and the indexed block table from the same clipped read. -/
section
variable (h : 0 < δ) (g : ∀ i, FormReady (m i) (j i) (o i))
  (f : ∀ i, FormRate δ (m i) (j i) (o i) (U i))

section

include h g f

theorem paid_stations (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i => stations (m i) (j i) (l i) (o i)) U := by
  let z := fun i => ((m i,j i),l i,o i)
  let y := fun i => formToRead (m i) (j i) (o i)
  have b := Paid.input (F:=F) (a:=z) (T:=U)
  have v : Paid F z y U := (b.fst.pair b.snd.snd).seq (paid_form h f)
  have t := v.seq ((Runs.Short.pay_tape y g).mono (fun i => (f i).tape h))
  have p := v.seq ((Runs.Short.pay_blocks (square_product F δ h) (by linarith) y g).mono
    (fun i => (f i).blocks h))
  have q := v.seq ((Fast.paid_spans y).mono (fun i => (f i).tape h))
  have a := Fixed.var (F:=F)
    (X:=Preparing F × Replace.Packet F × Mem (Grid F))
  have u := a.fst
  have s := fixed_page u.fst.fst u.fst.snd u.snd.fst u.snd.snd.fst.snd a.snd.fst a.snd.snd
  exact ((b.pair (t.pair p)).thenFixed s (fun i => (f i).min h)).pair q

end

/-! Recover the whole final rectangle from the block update with its product charge. -/
section

include h g f

theorem paid_walls :
    Paid F (fun i => ((m i,j i),o i)) (fun i => walls (m i) (j i) (o i)) U := by
  let y := fun i => formToRead (m i) (j i) (o i)
  let z := fun i => Runs.fold (y i).1.order (y i).2.1
  have s : 2 < 9/4+δ := by linarith
  have c := (paid_form h f).seq ((Runs.Short.pay_fold y g).mono
    (fun i => (Runs.area_bill _ s.le).trans ((f i).wall h)))
  exact c.seq ((Runs.pay_final (square_product F δ h) s z).mono (fun i => (f i).wall h))

theorem paid_cache (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i => Fast.cache (folio (m i) (j i) (l i) (o i)) (indexes (m i) (j i) (o i))) U :=
  (paid_stations h g f l).seq
    ((Fast.paid_cache _).mono (fun i => (f i).timing h (l i)))

end

/-! Publish readable stacks, pins and prices with logarithmic lookup cost. -/
section

include h g f

theorem paced_towers (l : I → Mem ℕ)
    (v : ∀ i, logFactor (o i).2.2.1.1 ≤ Q i) :
    Paced F (fun i => ((m i,j i),l i,o i))
      (fun i => (folio (m i) (j i) (l i) (o i)).towers) U Q := by
  let z := fun i => stations (m i) (j i) (l i) (o i)
  have p := Fast.Frozen.build_towers z (fun i => (g i).good (l i))
  exact ((paid_cache h g f l).paced Q).seq
    ((p.cap v).mono (fun i => (f i).timing h (l i)))

theorem paid_fees (l : I → Mem ℕ) :
    Paid F (fun i => ((m i,j i),l i,o i))
      (fun i =>
        ((folio (m i) (j i) (l i) (o i)).heads,(folio (m i) (j i) (l i) (o i)).fees)) U := by
  have p := (paid_cache h g f l).seq
    (Fast.paid_headers _ (fun i => (f i).min h) (fun i => (f i).width h))
  exact p.congr (fun i => Prod.ext ((g i).good (l i)).heads_eq ((g i).good (l i)).fees_eq)

end

end

end

end NR53.Repair.Actual.Middle
