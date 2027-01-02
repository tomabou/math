import NR53.SparsePressSlots
import NR53.FrameRunApply

/-! Incorporate the compressed stack into the actual post-exchange state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Pages.Compressed Phys.Reader.Collect.Balance

def readFactor (y : Sheet F) := Fast.Frozen.speed (directory y)

theorem paid_piles (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paced F a (fun i => (resume (a i)).1.1.2)
      (fun i => afterTime δ (a i)) (fun i => readFactor (a i)) := by
  have b := (paid_stack_directory h a g l q).paced (fun i => readFactor (a i))
  have w := Fast.Frozen.build_towers (fun i => Fast.parts (handed (a i)))
    (fun i => Fast.from_sheet (q i))
  exact b.seq (w.mono (fun i => (Fast.time_le (component (a i))).trans
    ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h (g i).1))))

theorem paid_slot_input (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paid F a (fun i => slotInput (a i)) (fun i => afterTime δ (a i)) := by
  have u := Paid.input (F:=F) (a:=a) (T:=fun i => afterTime δ (a i))
  have b := paid_handed h a g l q
  exact (paid_stack_directory h a g l q).pair (u.snd.fst.fst.fst.pair b.snd.snd.fst.fst)

/-! Assemble the entire resumed surface including the actually installed history. -/
section
open Restitch.Slim (fix_size fix_records)

theorem fix_boardTail :
    Fixed F (fun y : Package F => ((y.1.width,y.1.rows),y.1.blocks y.1.count)) := by
  have z := (Fixed.var (F:=F) (X:=Package F)).fst
  exact ((fix_size z).pair z.fst.fst.fst).pair (z.fst.snd.get (fix_records z))

set_option maxHeartbeats 900000 in
theorem paid_surface (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paced F a (fun i => (resume (a i)).1)
      (fun i => afterTime δ (a i)) (fun i => readFactor (a i)) := by
  have b : Budget (fun i => afterTime δ (a i)) := fun i =>
    (time_pos h (g i).1).trans (after_room h (g i).1).1
  have y := (paid_handed h a g l q).snd
  have f := y.thenFixed fix_boardTail b
  have v := paid_visible h a g l q
  have m := f.fst.pair (v.fst.pair (f.snd.pair y.snd.snd))
  let Q := fun i => readFactor (a i)
  have t := ((m.pair v.snd).pair y.snd.fst.snd.snd).paced Q
  have u := (y.fst.fst.fst.snd.fst.pair y.snd.fst).paced Q
  exact (t.pair (paid_piles h a g l q)).pair u

theorem paid_snapshot (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paced F a (fun i => ((resume (a i)).1,slotInput (a i)))
      (fun i => afterTime δ (a i)) (fun i => readFactor (a i)) :=
  (paid_surface h a g l q).pair ((paid_slot_input h a g l q).paced _)

end

end NR53.Branched.Restart
