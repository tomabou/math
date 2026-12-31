import NR53.WideLabPackHistory

/-! Both providers of old contact rows. The first starts at the thin lower piles. The second uses only the current file and its ranges. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d : Table} {f f₀ f₁ : Mem Bool} {w : Ids}

open Branched.Reduce
variable {x : Strip}

local notation "pt" => Postorder.Split.cut

open NR53.Branched NR53.Branched.Refill
variable {y : Refill.File F} {v : Fast.Ranges}

open Phys.Bands
variable {z : Postorder.Job F} {u : Ids}

open Phys Phys.Reader.Collect.Balance
variable {a₀ : Board} {ω : Replace.Packet F} {M : Mem (Pile F)}

variable {b₀ : Grid F}

theorem pay_low {s : ℝ} (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (a : ι → Board × Mem (Pile F))
    (g : ∀ i, Invoice s (a i).1 (T i)) {L : ι → ℝ} (h : Budget L)
    (q : ∀ i j, j < (a i).1.span → (logFactor ((a i).2 j).2.1:ℝ) ≤ L i)
    (l : ∀ i, area (a i).1.1.table.1 (a i).1.span * L i ≤ T i) :
    Paid F a (fun i => lowHistory (a i).1 (a i).2) T := by
  have t : Budget T := fun i => (g i).budget
  have w := Paid.input (F:=F) (a:=a) (T:=T)
  have d := w.fst.fst.seq ((paid_table _).mono (fun i => (g i).size))
  have c := (w.fst.pair d).seq (paid_clocks _ t (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((unit_fee _).trans (g i).size))
    (fun i => (g i).time))
  have b := (c.pair w.fst.snd).seq ((paid_ages _).mono (fun i => by
    change area (a i).1.span (a i).1.1.table.1 ≤ _
    rw [area,mul_comm]
    exact (g i).area))
  have z := (w.snd.pair (w.fst.snd.pair (d.fst.pair b))).seq
    ((paid_probes _ h q).mono l)
  exact (w.fst.pair (d.pair z)).seq (pay_history P hs g)

theorem pay_high {s : ℝ} (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (a : ι → Refill.File F × Fast.Ranges × Ids)
    (g : ∀ i, Invoice s (upper (a i).1 (a i).2.1 (a i).2.2,(a i).1.width) (T i))
    (q : ∀ i, ((a i).2.1.1.1:ℝ) ≤ T i)
    (l : ∀ i, area (upper (a i).1 (a i).2.1 (a i).2.2).table.1 (a i).1.width *
      (logFactor (a i).2.1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => highHistory (a i).1 (a i).2.1 (a i).2.2) T := by
  have t : Budget T := fun i => (g i).budget
  have w := Paid.input (F:=F) (a:=a) (T:=T)
  have x := paid_upper a t q
  have b := x.pair w.fst.fst.fst.snd.fst.fst.fst
  have d := x.seq ((paid_table _).mono (fun i => (g i).size))
  have z := (w.fst.pair (w.snd.fst.pair d)).seq ((paid_peaks _).mono l)
  exact (b.pair (d.pair z)).seq (pay_history P hs g)

end NR53.Wedge.Spin.Deferred.Ledger.Pack
