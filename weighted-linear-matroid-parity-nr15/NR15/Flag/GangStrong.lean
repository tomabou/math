import NR15.Flag.GangBoard
import NR15.Flag.GangArrive
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


def strongmono (n : ℕ) (S₀ : Selection r) (u : Port.Data F) :=
  S₀.card ≤ (ink n u).1

theorem issued [NeZero n] (v : Port.Ready t X X.live u)
    (dim : n = 2*(t.pairs+X.live.card)) :
    strongmono n X.live u := by
  obtain ⟨n₀,h,e,c,r,ρ,π,τ,s,Q,A₀,A,p,g⟩ := v
  have nh : n₀ = n := p.width.trans dim.symm
  subst n₀
  let f : ↥X.live → {i : Fin n // s i = true} :=
    fun j => ⟨e.fst (.inr j),(p.seats.color _).mpr j.property⟩
  have v : Function.Injective f := by
    intro i j hij
    have q : e.name (e.fst (.inr i)) = e.name (e.fst (.inr j)) :=
      congrArg (fun a => e.name a.val) hij
    simpa only [Reprice.Task.left,Sum.inr.injEq] using q
  have k := Fintype.card_le_of_injective f v
  rw [Fintype.card_coe] at k
  refine k.trans_eq ?_
  have w : Bands.colors n u.1.2.2.1.board.2.1 = s := funext p.shelf.values.color
  rw [← w,Fintype.card_subtype]
  exact (black_count _ _).symm

variable [NeZero n] {S₀ : Selection r} {e : Reprice.Task (Ordinary.Name p S₀) n} {A : Mat F r p}
  {J : Selection p} {S : Selection r} {w : Fin p → ℤ}
  {L₀ : Prices r k} {D : Chart.Marks F}

theorem count [NeZero m] (a : r ≤ m) :
    Fintype.card {i : Fin m // rowBits m r i = true} = r := by
  let e : Fin r ≃ {i : Fin m // rowBits m r i = true} :=
    ⟨fun i => ⟨⟨i.val,i.isLt.trans_le a⟩,decide_eq_true i.isLt⟩,
     fun i => ⟨i.val.val,of_decide_eq_true i.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

theorem landed
    (v : Crew h (h.d+1) clocks e A w L₀ J S y D)
    (a : h.rows ≤ n) :
    (ink n (endAt n p h.N h.H h.a y L)).1 = h.rows := by
  obtain ⟨I,i₁,i₂,k,O,D,book,side,j,g,eq,v⟩ := v
  unfold endAt
  rw [eq]
  have c : Bands.colors n g.z.board.2.1 = g.bits :=
    funext v.work.live.ready.ok.values.color
  refine Eq.trans ?_ (count a)
  rw [← v.work.live.check,← c,Fintype.card_subtype]
  exact black_count _ _

theorem strong_end
    (v : Crew h (h.d+1) clocks e A w L₀ J S y D)
    (a : h.rows ≤ n) (b : S₀.card ≤ h.rows) :
    strongmono n S₀ (endAt n p h.N h.H h.a y L) :=
  b.trans_eq (landed v a).symm

end NR15.Stairs.Gangway

