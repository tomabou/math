import FastLDMI.Blocking.Pipe.Wide.Prepare

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800
variable {V W D K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q ℓ C G L M : ℕ} {d : Curve.Sizes}
  {θ : MM.Kernels} {z : Slots} {bal : Curve.Balanced d}
open BandInput Mosaic
variable {u : BandInput d V W D K} {live : SetOf d} {ω : BandInput.Swift.Reader}
variable {x : Tools} {out : u.Log live} {m₀ : Archive.State d K} {c₀ : Archive.Context d K}

def service (x : Tools) (u : BandInput d V W D K) :=
  Service.mk u.table u.lens x.columns x.base d.bulk

def rounds (x : Tools) (u : BandInput d V W D K) (r : Swift.Solution d D K) :=
  Numeric.rounds (service x u) r.request

variable (v : Covers x d k c t) (g : u.table.pending.length ≤ k)
include v g

theorem valid : (service x u).Valid c :=
  service_rule v.column (positive_capacity v.balance) v.balance.positive _ _ le_rfl g

variable {y : Result (Swift.Solution d D K)}

theorem received (b : Swift.Report u live y out) :
    ∃ A l, (rounds x u y.value).value = A::l ∧ stores u.raw A y.value.request.cache := by
  obtain ⟨l,ls,h,p⟩ := b.fresh
  simp only [rounds,Numeric.rounds,walk_value,h,List.map_cons]
  exact ⟨_,_,rfl,Service.serves (valid v g) p (by simp [stores])⟩

theorem send_time {T : Type} {l : Scalar.Ledger (Index d) T} {gas : ℕ}
    (w : Regulated d.levels d.trail (7*d.levels+3) gas l) :
    ((execution (service x u) l).cost+25)*d.bulk*d.levels ≤
    2500000*c*(gas+d.trail) := by
  have p := (Nat.le_mul_of_pos_right d.capacity v.balance.positive).trans v.column.area
  have b := Service.cost (valid v g) l (Numeric.prepare K d.capacity).value
  have m := (ready_pay v.balance).trans (Nat.le_add_left d.trail gas)
  have i := prepare_cost (K:=K) d.capacity
  have j : callWith 1+(Numeric.prepare K d.capacity).cost+callWith 3+produce 1+25 ≤
      30*(d.capacity+1)+60 := by scalar_charges
  have h := add_weight p v.column.work m j b (Numeric.volume v.balance w)
  unfold execution
  dsimp only
  convert h using 1
  ring

theorem tenures (p : Swift.Report u live y out) (s : u.Room) :
    (rounds x u y.value).cost*d.bulk*d.levels ≤ searches d.capacity *
      (2500000*c*(50000*Fuel.units d (u.roots live out) out.size+d.trail)) +
        5*d.bulk*d.levels := by
  rw [Nat.mul_assoc,Nat.mul_assoc 5]
  have q := p.runs.trans (Fuel.search_mono s.size)
  refine (walk_scaled _ _ ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ q) _)
  intro l i
  rw [←Nat.mul_assoc]
  exact send_time v g (p.volume l i)


end
end FastLDMI.Blocking.Tree.Tier.Wide
