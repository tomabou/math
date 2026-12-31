import NR53.InitLabPeriodStrideStock
import NR53.InitLabPeriodDualOpening
import NR53.InitLabPeriodReverseValid

/-! Prepare the first executable turn with its parameters, saved input, mask, ledger and both thin towers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}

open Packing Skew Skew.Hubs Ledger
variable {a : Settings} {z : State F} {s : Slim.Start F} {board : Flip.Board F} {log₀ : Ledger.Log F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)}

namespace Booking
variable {a₀ : I → Settings} {z₀ : I → State F} {s₀ : I → Slim.Start F}
  {b₀ : I → Flip.Board F} {l₀ : I → Ledger.Log F} {N₁ : I → ℕ}

abbrev Supply (F : Type) := Broad.Input F × Slim.Start F × Flip.Board F × Ledger.Log F

def supply (a : Settings) (z : State F) (s : Slim.Start F) (board : Flip.Board F)
    (log₀ : Ledger.Log F) : Supply F := (Broad.before a z,s,board,log₀)

theorem fixed_params : Fixed F (fun x : Supply F =>
    (Period.limit x.1.1,x.1.1.1.1,x.1.2.1,Projection.params x.1.1)) := by
  have q := Fixed.var (F:=F) (X:=Supply F)
  have u := q.fst.fst.snd.fst.fst
  have d := ((Fixed.num 5).times (u.seq (NR53.Interval.fixed_power 2))).inc (.num 2)
  exact d.pair (q.fst.fst.fst.fst.pair
    (q.fst.snd.fst.pair (u.pair (q.fst.fst.snd.fst.snd.pair (.bit false)))))

variable (h : 0 < δ) (v : ∀ i, Good (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i) (N₁ i))
include h v

set_option maxHeartbeats 1300000 in
theorem equipped :
    Paced F (fun i => supply (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i))
      (fun i => (entryTables (a₀ i) (z₀ i),(firstTurn (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i)).source))
      (fun i => price δ (a₀ i) (N₁ i)) (fun i => 17*logFactor (N₁ i)) := by
  let x := fun i => supply (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i)
  let y := fun i => firstTurn (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i)
  let T₀ := fun i => price δ (a₀ i) (N₁ i)
  let Q₀ := fun i => 17*logFactor (N₁ i)
  have b : Budget T₀ := fun i => budget h (v i).room
  have t := Paced.input (F:=F) (a:=x) (T:=T₀) (Q:=Q₀)
  have p := t.fst.pair t.snd.fst
  have r := p.thenPaid (plan h v)
  have u := t.fst.snd.snd.snd
  have k : Paced F x (fun i => (y i).kit) T₀ Q₀ :=
    ((t.thenFixed (.num 0) b).pair r.snd.snd).pair
      ((p.thenPaid (stock h v)).pair (t.snd.fst.pair
        (u.snd.pair (t.snd.snd.fst.pair u.fst.snd))))
  have q := (k.pair (p.seq (thin h v))).thenPaid
    ((Kit.opening (D:=fun i => (a₀ i).2.1.1^2) (N:=N₁)
      (fun i => (y i).kit) (fun i => (v i).ready)).mono fun i => opening h (v i).room)
  exact r.fst.fst.pair (q.pair (r.fst.snd.pair
    ((t.thenFixed fixed_params b).pair t.snd.snd.snd)))

theorem program :
    Paced F (fun i => supply (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i))
      (fun i => (entryTables (a₀ i) (z₀ i),(firstTurn (a₀ i) (z₀ i) (s₀ i) (b₀ i) (l₀ i)).source))
      (fun i => entryCost δ (a₀ i) (N₁ i)) (fun i => logFactor (N₁ i)) :=
  Reversal.reserve (L:=17) ((equipped h v).grow 499 (fun i => by norm_num [price]))

end Booking
end Bound

end NR53.Branched.Rescan.Period
