import NR53.SparsePressConnect
import NR53.ThinRunView
import NR53.UncutResetDirect

/-! Run the event-driven reader on the thin columns at exactly the original reader fee. -/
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

open Phys.Reader.Collect.Splitter

theorem control_compacted (a : ι → Depot F) (g : ∀ i, runsReady (a i)) :
    Paid F (fun i => Window.control (a i)) (fun i => compacted (a i))
      (fun i => readerFee (unroll (a i))) := by
  have q := fixed_unroll.paid (fun i => Window.control (a i)) (fun i => read_pos (a i))
  have e (i : ι) : Phys.Reader.Collect.Rapid.Good (unroll (a i)).1.1.1 (unroll (a i)) := by
    rw [(g i).size];exact g i
  apply (q.seq (opening_stripped _ e)).congr
  intro i
  rw [(g i).size];rfl

theorem control_input (a : ι → Sheet F) (g : ∀ i, runsReady (a i).1) :
    Paid F (fun i => limited (a i)) (fun i => sparseInput (a i)) (fun i => openTime (a i)) := by
  let U := fun i => openTime (a i)
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have y := Paid.input (F:=F) (a:=fun i => limited (a i)) (T:=U)
  have r := y.fst.seq ((control_compacted (fun i => (a i).1) g).mono (fun i => (b i).2.1))
  have d := y.fst.fst.fst.fst.fst.fst
  have s := Reduce.Peel.paid_projection N Q P (T:=U) (fun i => (b i).1)
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans (b i).2.2.1)
  have k := (d.pair (r.pair y.snd.snd.snd)).seq s
  have l := (y.snd.snd.fst.pair k.snd.fst).seq
    ((Reduce.Peel.paid_output _).mono (fun i => (b i).2.2.2))
  exact (y.snd.fst.pair (l.pair k.snd.snd)).pair k.fst

end NR53.Branched.Restart
