import Rank2.OnlineLoop.Allowance
import Rank2.OnlineLoop.Physical

/-! Continue a move through the update subroutine. The physical
wire of the join is built from the resident and the move, not from
a reconstructed ambient register file. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}
open OnlineSchedule OnlineAssets
variable {s : Lane m p} {N : ℕ} {A : Wire}

variable {u : ℕ}

theorem moved_cost (hu : u = settlementFee m t) (b : ℕ) :
    u+updateFee m t+b+1 ≤ tailFee m t b := by
  unfold tailFee
  omega

abbrev AfterUpdate (T : Assets f d m p) (j : Design m n p)
    (g : Guest m p) (x : Movement g.lane.spec)
    (hi : g.lane.spec.delay ≤ j.block) (J : Tail d n m p) (c N t b : ℕ) (A : Wire) :=
  ∀ r : Guard (Link A x.view d n), Inspect.Files r.spec.old c 32 →
    EC r.spec.parcel c 32 →
    FF' (proceed r.spec T j hi J) (Option.map State.model) N (tailFee m t b)

theorem before_le (m c t : ℕ) (h : threshold m c t ≤ N) : before c t ≤ N :=
  (ranges m c t).2.1.trans h

@[noinline,nospecialize] def updateAt (s₀ : Settles) (z₀ : Updates)
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (g : Guest m p) (x : Movement g.lane.spec) (hi : g.lane.spec.delay ≤ j.spec.block)
    (hN : threshold m c t ≤ N) (u : ℕ) (hu : u = settlementFee m t)
    (J : Guard (Tail d n m p)) (w : Next J.spec N b) (A : Wire) :
    AfterUpdate T.spec j.spec g x hi J.spec c N t b A := by
  intro r old parcel
  have hb := before_le m c t hN
  let a := z₀ d m n p c t N u f T j g.lane g.card x v z A r old parcel hi hb
    (Eq.mp (congrArg (Proceed d x.view f.spec j.spec (before c t) (16*t+1024) N) hu.symm)
      (s₀ d m n p c t N f j g.lane g.card x z hN))
  unfold Loop.proceed
  exact (GF.finish (q:=J.spec) (r:=Option.map State.model) a w).pad (moved_cost hu b)

@[noinline,nospecialize] def registers (d n c : ℕ) (g : Guest m p) :
    Inspect.Files (Registers.access g.lane.spec d n) c 16 :=
  Inspect.Files.access _ _ _ _

@[noinline,nospecialize] def left (d n c : ℕ) (g : Guest m p) (x : Movement g.lane.spec)
    (r : Inspect.Files (Registers.access g.lane.spec d n) c 16) :
    Inspect.Files ((Registers.access g.lane.spec d n).pull
      (Code.fst (B:=x.view.Parcel n))) c 32 :=
  (r.pull EC.fst).mono le_rfl (by decide)

@[noinline,nospecialize] def moved (s₀ : Settles) (z₀ : Updates)
    (f : Guard Rates) (T : Guard (Assets f.spec d m p)) (j : Guard (Design m n p))
    (v : Program T.spec c t) (z : Blueprint f.spec j.spec c t)
    (g : Guest m p) (x : Movement g.lane.spec) (hi : g.lane.spec.delay ≤ j.spec.block)
    (hN : threshold m c t ≤ N) (u : ℕ) (hu : u = settlementFee m t)
    (J : Guard (Tail d n m p)) (w : Next J.spec N b) :
    FF' (Loop.decideNext (Registers.access g.lane.spec d n) T.spec j.spec hi J.spec
      (.moved x.view)) (Option.map State.model) N (tailFee m t b) := by
  rw [Loop.decideNext]
  let A := Both (laneWire d n g) (packet n g x)
  have hA : A = Both (g.lane.spec.wire d n) (x.view.Parcel n) :=
    congrArg₂ Both (laneWire_eq d n g) (packet_eq n g x)
  let h := Eq.mp (congrArg (AfterUpdate T.spec j.spec g x hi J.spec c N t b) hA)
    (updateAt s₀ z₀ f T j v z g x hi hN u hu J w A)
  refine Guard.call
    (P:=fun r : Link (Both (g.lane.spec.wire d n) (x.view.Parcel n)) x.view d n =>
      Inspect.Files r.old c 32 → EC r.parcel c 32 →
      FF' (proceed r T.spec j.spec hi J.spec) (Option.map State.model) N (tailFee m t b)) h
    ⟨(Registers.access g.lane.spec d n).pull .fst,.snd⟩ ?_ ?_
  · exact left d n c g x (registers _ _ _ _)
  · exact EC.snd.pad

end Rank2.OnlineLoop
