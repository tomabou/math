import NR53.WideLabParcelVector
import NR53.WideLabReleaseStamp

/-! The exact input needed for release, computed from a thin cabinet with no coefficient oracle. -/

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

include v

theorem paid (p : 0 < δ) (t : δ ≤ 1/2) (d m : ι → ℕ) (l : ι → Ordinary.Answer) :
    Paid F (fun i => (((u i).physical,d i,m i),l i))
      (fun i => (l i,(u i).present (d i) (m i) (l i)))
      (fun i => entryFee δ (η₀ i) (N₀ i) 15) := by
  let w := fun i => (((u i).physical,d i,m i),l i)
  have x := Paid.input (F:=F) (a:=w) (T:=Λ)
  have b := x.fst.fst
  have s := b.snd.fst
  have n := s.fst.fst.fst.fst.fst.snd.fst.fst.fst
  have a := s.fst.snd.fst
  have j := (n.pair (x.fst.snd.snd.pair x.fst.snd.fst)).pair
    (a.pair (a.snd.fst.pair x.snd.snd))
  have board := b.snd.snd.snd.snd.snd
  have g := fun i => (v i).scale p t
  have r := (b.seq (script v g)).fst
  have z := b.seq (vectors v g (square_product F δ p) (by linarith) p t)
  have y : Paid F w (fun i => (l i,(u i).present (d i) (m i) (l i))) Λ :=
    x.snd.pair (j.pair (board.pair (r.pair z)))
  exact y.grow 100000000000000000 (fun i => by
    rw [Nat.cast_ofNat]
    exact le_rfl)

end NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun
