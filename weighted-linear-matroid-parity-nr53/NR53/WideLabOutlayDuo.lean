import NR53.WideLabOutlayTicket
import NR53.WideLabInvocationPaid

/-! Only rows in the actual pivot support are fetched, for both the contact board and its restriction. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Nested Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open scoped Classical
open Branched Branched.Rescan.Period Branched.Rescan.Period.Hidden
open Phys Phys.Reader Phys.Reader.Collect Phys.Reader.Collect.Splitter
open Front Front.Pile Pack
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {η N n m r s q k j : ℕ} {b : Carton F} {ι : Type*}
    {u : ι → Carton F} {η₀ N₀ : ι → ℕ} {T : ι → ℝ} {z : Pack.Strip}

variable (v : Size b η N δ) (e : Scale δ η N)

def Carton.calls (b : Carton F) : Duo F := (b.notice.script.1,b.notice.choices,b.main,b.ordinary)

namespace Size
include v

theorem auxiliary : b.mainRequest.1.1 ≤ 600*N := by
  rw [v.main,Ledger.span]
  have := v.wide
  omega

theorem direct_size :
    (direct b.mainRequest).marked.1 ≤ 48*η^12 :=
  (marks_count ..).trans_le v.touched

include e

theorem aux_size : (Ledger.span b.desk.log.route.1:ℝ) ≤ outlay δ η N := by
  rw [v.ext,←v.main]
  exact e.short_le (by have := v.auxiliary;omega)

theorem contact_charge : (direct b.mainRequest).cost ≤ outlay δ η N :=
  e.area (m:=(direct b.mainRequest).marked.1) (n:=b.mainRequest.1.1)
    (by have := v.direct_size;omega) (by have := v.auxiliary;omega)

theorem ordinary_charge :
    (sourceRows b.dim b.desk.log.route b.oldRequest).cost ≤ outlay δ η N :=
  e.area (m:=b.active.1) (n:=b.dim) (by have := v.changes;omega)
    (by have := v.screen_lt;omega)

theorem dual : b.calls.Fits (9/4+δ) (outlay δ η N) :=
  ⟨v.dispatch e,v.first,v.second,
    e.batch (b.main.assay b.notice.script.1).batch v.touched v.num v.auxiliary,
    e.batch (b.ordinary.assay b.notice.script.1).batch
      ((marks_count b.dim b.mask).symm.trans_le v.changes) v.num
      (by change b.dim ≤ _;have := v.screen_lt;omega)⟩

end Size

end NR53.Wedge.Spin.Deferred.Ledger.Masks
