import NR53.WideLabParcelInitial
import NR53.WideLabOutlayDuo

/-! Build the tagged agenda and both operand watch lists using individual lookups. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
open Finset Nested Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open scoped Classical
open Branched Branched.Rescan.Period Branched.Rescan.Period.Hidden
open Phys Phys.Reader Phys.Reader.Collect Phys.Reader.Collect.Splitter
open Front Front.Pile Pack
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {η N n m r s q k j : ℕ} {b : Carton F} {ι : Type*}
    {u : ι → Carton F} {η₀ N₀ : ι → ℕ} {T : ι → ℝ} {z : Pack.Strip}

variable (v : ∀ i, Size (u i) (η₀ i) (N₀ i) δ)
    (e : ∀ i, Scale δ (η₀ i) (N₀ i))
local notation "Λ" => (fun i => outlay δ (η₀ i) (N₀ i))
local notation "I₀" => (fun i => Carton.physical (u i))

theorem paid_image (p : ι → Mem ℕ × Ids) (h : Budget T)
    (l : ∀ i, ((p i).2.1:ℝ) ≤ T i) :
    Paid F p (fun i => imageIds (p i).1 (p i).2) T := by
  let y := Fixed.var (F:=F) (X:=(Mem ℕ × Ids) × ℕ)
  exact Paid.input.snd.fst.pair (Fixed.right.fst.payTab (.num 0)
    (y.fst.fst.get (y.fst.snd.snd.get y.snd)) p h l)

include v e

theorem orders : Paid F I₀ (fun i => (u i).orders) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have h := x.snd.fst.fst.fst.fst.fst.fst.snd.snd
  have l := x.fst.snd.fst.fst
  have y := page v e
  exact ((h.fst.pair h.snd.fst.snd).pair (y.fst.pair y.snd.snd)).pair
    (l.snd.snd.fst.pair
      (x.fst.snd.snd.snd.snd.snd.snd.fst.pair l.fst.snd.snd))

theorem watched :
    Paid F I₀ (fun i => ((u i).upper.source,(u i).upper.ranges,(u i).watch)) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have y := x.snd.fst.fst.fst
  have l := x.fst.snd.fst.fst
  exact y.fst.pair (y.snd.pair
    ((l.fst.snd.snd.pair l.snd.snd.fst).seq
      (paid_image _ (fun i => (e i).money) (fun i => (v i).list_count (e i)))))

theorem enumerated : Paid F I₀ (fun i => (u i).active) Λ := by
  have x := Paid.input (F:=F) (a:=I₀) (T:=Λ)
  have d := x.snd.fst.fst.fst.fst.fst.fst.snd.fst.fst.fst
  have y := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact (d.pair x.snd.snd.fst).seq (Fixed.left.enumerate (y.fst.snd.get y.snd) _
    (fun i => (e i).money) (fun i => (v i).screen_size (e i)))

theorem plan : Paid F I₀ (fun i => (u i).orders.plan) Λ :=
  (orders v e).seq ((Agenda.paid_plan _).mono (fun i => (v i).directions (e i)))

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
