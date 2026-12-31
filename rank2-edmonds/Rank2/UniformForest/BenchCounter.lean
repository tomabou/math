import Rank2.UniformForest.BenchCopy
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}


@[macro_inline] def sendAt {Q : Scene m p} {v : Code A (Scene.wire d n Q)}
    (z : VisitState m p) (h : viewScene z = Q) (w : EC v c a) :
    GF (.send (V:=Scene.wire (m:=m) (p:=p) d n) Q v) viewScene c (a+1) := by
  have H : Flow.send (V:=Scene.wire (m:=m) (p:=p) d n) Q v =
      Flow.send (V:=Scene.wire (m:=m) (p:=p) d n) (viewScene z)
        (Eq.mp (congrArg (fun i => Code A (Scene.wire d n i)) h.symm) v) := by
    subst Q
    rfl
  rw [H]
  exact GF.send z (Eq.mp
    (show EC v c a = EC
      (Eq.mp (congrArg (fun i => Code A (Scene.wire d n i)) h.symm) v) c a by
      subst Q; rfl) w)

theorem cost_mono {i j : ℕ} (h : i ≤ j) : cost i ≤ cost j :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) (limit_mono (Nat.succ_le_succ h))

theorem made {I : Type} [Fintype I] {key : Address I} (x : Indexed I key)
    (hx : Fintype.card I ≤ width m) :
    OnlineLocal.Charge (compress x) (cost (width m)) :=
  ⟨(compress_ok x).work.trans (cost_mono hx), Nat.eq_zero_of_le_zero (compress_ok x).peak⟩

abbrev allot (m : ℕ) := 350+cost (width m)+1+cost (width m)+1

@[macro_inline] def accepted (d n : ℕ) (z : Drafted m p)
    (k : ℕ) (hk : Bound z.lane.spec k) (hc : 20 ≤ c) :
    GF (Link.counter (d:=d) (n:=n) k z.view) viewScene c (allot m) := by
  rw [Drafted.view,Link.counter,ite_eq_left hk]
  let i := compress z.data.rows
  let j := compress z.data.cols
  let x := switch z.lane z.data k hk i.val (compact_fee z.data.rows) j.val (compact_fee z.data.cols)
  let v := Inspect.Files.access z.lane.spec d n c
  let t := Fresh.capture x
  let y := Fresh.renew x t.val
  -- Hand off materialized lookups, so a later query never walks a
  -- chain of sum tags and renamings from earlier rounds.
  refine GF.mono ?_ le_rfl (Fresh.enough m)
  exact GF.charge j (Fresh.interval z.data.cols hk.2.1)
    (GF.charge i (Fresh.interval z.data.rows hk.1)
      (GF.charge t (Fresh.captured x)
        (sendAt (.inr (guestOf y)) (guestOf_ok y)
          (OnlineRename.files z.data.rows z.data.cols v (by omega)).store)))

@[noinline,nospecialize] def shorten (d n k : ℕ) (z : Drafted m p)
    (hc : 20 ≤ c) :
    GF (Link.counter (d:=d) (n:=n) k z.view) viewScene c (allot m) := by
  if h : z.data.rows.numbering.size ≤ width m ∧ z.data.cols.numbering.size ≤ width m ∧
      z.data.depth ≤ width m ∧ k ≤ width m then
    rw [size z.data.rows,size z.data.cols,z.data.held] at h
    exact accepted d n z k h hc
  else
    rw [size z.data.rows,size z.data.cols,z.data.held] at h
    rw [Drafted.view,Link.counter,ite_eq_right h]
    exact GF.fail.mono le_rfl (by unfold allot;omega)

end Handover
end Rank2.UniformForest.Interior
