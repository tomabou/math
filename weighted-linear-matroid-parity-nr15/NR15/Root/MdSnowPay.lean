import NR15.Root.MdSnowy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root.Mid
namespace Cut
namespace Lens
open NR15.Root NR15.Root.Tidy NR15.Root.Pivot
open NR53.Phys NR53.Postorder.Split
open NR53.Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Λ : ι → ℝ} {δ₀ : ℝ}
abbrev Parcel (F : Type) := Vote F × Scroller F
abbrev Staged (F : Type) := Bundle F × Mem ℕ × (Grid F × Grid F) × Primer F × Primer F

namespace Parcel
variable (x : Parcel F)
abbrev scope := x.1.1
abbrev n := x.scope.width
abbrev r := x.1.2
abbrev old := x.2.1
abbrev D := x.2.2.1
abbrev p := x.2.2.2
abbrev view := x.old.board.2.2
abbrev cold := coldJob x.n x.scope x.r x.old x.D x.p
abbrev hot := hotJob x.n x.scope x.r x.old x.D x.p
abbrev mask := x.scope.cover x.r
abbrev piece := x.scope.dressAt x.r x.old
def staged : Staged F := (x.piece,x.mask,
    (strips x.n x.scope.depth x.scope.bits x.mask x.view,
     residue x.n x.scope.depth x.scope.bits x.mask x.view),x.cold,x.hot)

def original := Lens.store x.scope x.r x.old (fake x.n x.scope)
def note := localAt x.n x.scope.depth x.mask x.old.owner
def saved := Binder.initial x.piece.2.2 F

structure Fee (s : ℝ) : Prop where
  toll : x.scope.toll ≤ s
  room : NR15.Root.Match.Room x.n (NR15.Compact.Size x.scope.bits x.n) s
  count : (x.D.1:ℝ)+1 ≤ s
  work : (x.D.1:ℝ)*(x.n+1:ℝ) ≤ s

variable (X : ι → Parcel F) (v₀ : ∀ i, Fee (X i) (Λ i))
include v₀

set_option maxHeartbeats 1300000 in
theorem paid_staged : Paid F X (fun i => (X i).staged) Λ := by
  let z := fun i => (X i).scope
  let r := fun i => (X i).r
  have p : ∀ i, (z i).money ≤ Λ i := fun i => (z i).money_le_toll.trans (v₀ i).toll
  have t : ∀ i, (z i).stretch ≤ Λ i := fun i => (z i).money_high.trans (p i)
  have a : Budget Λ := fun i => (z i).stretch_one.trans (t i)
  have d : ∀ i, ((z i).depth:ℝ) ≤ Λ i := fun i => (z i).depth_ok.trans (t i)
  have u : Paid F X X Λ := Paid.input
  have s := u.fst.seq (paid_query (F:=F) _ p)
  have c : Paid F X (fun i => (X i).piece) Λ :=
    (u.fst.pair (u.snd.fst.fst.fst.snd.pair u.snd.fst.snd.fst)).seq
      (paid_freeze _ (fun i => (v₀ i).toll))
  have g := u.fst.fst
  have j := (g.pair s).pair u.snd.snd
  have cut (hot) : Paid F X (fun i => dirs (z i) (r i) (X i).D (X i).p hot) Λ :=
    j.seq (paid_dirs hot _ r a (fun _ => rfl) d (fun i => (v₀ i).count) (fun i => (v₀ i).work))
  have y : Paid F X (fun i => (X i).staged.2.2.1) Λ :=
    (g.fst.fst.pair (g.snd.snd.pair
      (g.snd.fst.fst.pair (s.pair u.snd.fst.fst.fst.fst.snd.snd)))).seq
        (both_rows _ a (fun i => (v₀ i).room))
  have cold₀ : Paid F X (fun i => (X i).cold) Λ :=
    ((g.fst.fst.pair c.fst.snd).pair (g.snd.snd.pair u.snd.fst.fst.fst.snd)).pair (cut false)
  have hot₀ : Paid F X (fun i => (X i).hot) Λ :=
    ((g.fst.fst.pair c.fst.fst).pair (g.snd.snd.pair c.snd.fst.fst)).pair (cut true)
  exact c.pair (s.pair (y.pair (cold₀.pair hot₀)))

theorem paid_note : Paid F X (fun i => (X i).note) Λ := by
  have t : ∀ i, (X i).scope.stretch ≤ Λ i := fun i =>
    (X i).scope.money_high.trans ((X i).scope.money_le_toll.trans (v₀ i).toll)
  have a : Budget Λ := fun i => (X i).scope.stretch_one.trans (t i)
  have d : ∀ i, ((X i).n:ℝ) ≤ Λ i := fun i => (v₀ i).room.1
  let Z := Parcel F × Staged F
  have n : Fixed F (fun z : Z => z.1.n) := by circuit
  have k : Fixed F (fun z : Z × ℕ => if z.1.2.2.1 z.2 < z.1.1.scope.depth
      then z.1.1.old.owner z.2 else z.2) := by circuit
  exact (Paid.input.pair (paid_staged X v₀)).seq (n.payTab (.num 0) k _ a d)

theorem paid_saved : Paid F X (fun i => (X i).saved) Λ := by
  have t : Budget Λ := fun i => (X i).scope.stretch_one.trans
    ((X i).scope.money_high.trans ((X i).scope.money_le_toll.trans (v₀ i).toll))
  exact (paid_staged X v₀).fst.snd.snd.seq
    (Binder.pay_initial _ t (fun i => (v₀ i).room.1))


end Parcel

abbrev Limits := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Request (F : Type) := Limits × Parcel F
abbrev Two (F : Type) :=
  (Scroller F × Scroller F) × Binder F × Mem ℕ × Mem ℕ × Mem Bool

namespace Request
variable (x : Request F)
abbrev cargo := x.2
abbrev n := x.2.n
abbrev N := x.1.1
abbrev H := x.1.2.1
abbrev a := x.1.2.2.1
abbrev b := x.1.2.2.2.1
abbrev M := x.1.2.2.2.2.1
abbrev m := x.1.2.2.2.2.2
abbrev left := report x.2.cold
abbrev right := report x.2.hot
abbrev cold := x.2.scope.coldTape x.2.r
abbrev bits := x.2.scope.bits
abbrev grid := exposure x.n x.N x.H x.a x.b x.M x.2.scope x.2.r x.2.old x.2.D x.2.p x.2.view

def data : Two F :=
  ((archive x.n x.2.scope x.2.r x.2.old x.2.D x.2.p x.2.view,
    showcase x.n x.N x.H x.a x.b x.M x.2.scope x.2.r x.2.old x.2.D x.2.p x.2.view),
    x.2.saved,x.2.mask,x.2.piece.2.1.2.2.1,x.2.old.cut)

structure Open : Prop where
  coldJob : Tilt.Enabled x.2.cold x.N x.H x.b x.M
  hotJob : Tilt.Enabled x.2.hot x.N x.H x.b x.m
  move : Shell.Qualified x.n x.N x.H x.a (x.b+1) x.M x.cold x.left.2.1 x.left.2.2 x.bits

structure Cost (δ : ℝ) (s : ℝ) : Prop extends Parcel.Fee x.2 s where
  cold : Tilt.idleFee δ x.N x.H x.M ≤ s
  hot : Tilt.idleFee δ x.N x.H x.m ≤ s
  move : Slice.price δ x.N x.H x.M ≤ s

variable (X : ι → Request F) (d : 0 < δ₀) (o : ∀ i, Open (X i))
  (v₀ : ∀ i, Cost (X i) δ₀ (Λ i))
include d o v₀

set_option maxHeartbeats 2000000 in
theorem paid : Paid F X (fun i => (X i).data) Λ := by
  have a : Budget Λ := fun i => (X i).2.scope.stretch_one.trans
    ((X i).2.scope.money_high.trans ((X i).2.scope.money_le_toll.trans (v₀ i).toll))
  have j : Paid F X X Λ := Paid.input
  have u := j.snd.seq (Parcel.paid_staged _ (fun i => (v₀ i).toFee))
  have f := j.snd.seq (Parcel.paid_note _ (fun i => (v₀ i).toFee))
  have h := j.snd.seq (Parcel.paid_saved _ (fun i => (v₀ i).toFee))
  have g := j.fst
  have r := g.snd.fst
  have k := g.snd.snd.snd.snd
  have e : Paid F X (fun i => (X i).left) Λ :=
    (u.snd.snd.snd.fst.pair (r.pair k.fst)).seq
      ((Tilt.paid_report d (fun i => (o i).coldJob)).mono (fun i => (v₀ i).cold))
  have z : Paid F X (fun i => (X i).right) Λ :=
    (u.snd.snd.snd.snd.pair (r.pair k.snd)).seq
      ((Tilt.paid_report d (fun i => (o i).hotJob)).mono (fun i => (v₀ i).hot))
  have n := j.snd.fst.fst.fst.fst
  have b := j.snd.fst.fst.snd.snd
  have ids : Fixed F (fun x : Request F => ((x.n,x.N,x.H,x.b+1,x.M),x.a,false)) := by circuit
  have p := ids.paid X a
  have m : Paid F X (fun i => (X i).grid) Λ :=
    (((p.fst.pair (b.pair (u.fst.fst.snd.pair e.snd))).pair u.snd.snd.fst.snd).pair p.snd).seq
      ((Road.paid_go d (fun i => (o i).move) _).mono (fun i => (v₀ i).move))
  have cold := (((((n.pair (b.pair u.snd.snd.fst.fst)).pair j.snd.snd.fst.fst.fst.snd).pair
    u.fst.fst.snd).pair (f.pair j.snd.snd.fst.snd.snd)).pair e.snd)
  have hot := (((((n.pair (b.pair m)).pair u.fst.snd.fst.fst).pair z.fst).pair
    (u.fst.snd.fst.snd.fst.pair u.fst.snd.fst.snd.snd.snd)).pair z.snd)
  exact (cold.pair hot).pair (h.pair (u.snd.fst.pair
    (u.fst.snd.fst.snd.snd.fst.pair j.snd.snd.fst.snd.snd)))

end Request

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
