import Rank2.UniformForest.Execute
import Rank2.Forest.BfsSelect

/-! Decode the concrete tree map and inheritance pointers at all
sites. In particular, no abstract shortest path or component lookup
is used in producing these vectors or in materializing the snapshot. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}
open UniformDense (Post tick pass fill fillW fill_ok)
variable {x : Vector (Cell m) m} {N : ℕ}

structure Frames (m : ℕ) where
  ticket : Vector (Ticket m) m
  advice : Vector (Advice m) m

def unpack (y : Packet m) : Run (Frames m) :=
  pass (fill (getTicket y)) fun t =>
  pass (fill (getAdvice y)) fun a =>
    .step ⟨t,a⟩ 6

def observe (x : Vector (Cell m) m) : Run (Frames m) :=
  pass (execute x) unpack

def observeW (m : ℕ) :=
  let a := fillW m (rate (allowance m)+4+20)
  time m + 4 + (a+4+(a+4+6))

structure Read (z : Forest.Bfs.Sheet m) (f : Frames m) : Prop where
  ticket : ∀ v, f.ticket.get v = inspect z v
  advice : ∀ v, f.advice.get v = gather z (inspect z) v

theorem observe_ok (x : Vector (Cell m) m) :
    Post (observe x) (observeW m) 0 (Read (fun v => x.get v)) := by
  refine (execute_ok x).pass (b':=0) (w':=_) (fun y h => ?_)
  refine (fill_ok (f:=getTicket y) (getTicket_ok h)).pass (b':=0) (w':=_) (fun t ht => ?_)
  exact (fill_ok (f:=getAdvice y) (getAdvice_ok h)).pass (b':=0) (w':=6)
    fun a ha => ⟨⟨ht,ha⟩,le_rfl,le_rfl⟩

theorem observe_bound (m : ℕ) :
    observeW m ≤ 500000 * (m+1) * rate (allowance m) := by
  have h := rate_large (allowance m)
  generalize hq : rate (allowance m) = q at h
  unfold observeW fillW time
  rw [hq]
  unfold allowance
  nlinarith

def Frames.payload (f : Frames m) : ListOut m :=
  fun v => (card (f.ticket.get v),put (f.advice.get v))

theorem Read.payload {z : Forest.Bfs.Sheet m} {f : Frames m} (h : Read z f) :
    f.payload = expected z := by
  funext v
  rw [Frames.payload,h.ticket,h.advice]
  rfl

variable {I : Type} {F : Forest.Atlas m I} {P : Forest.Plan F}
    {f : Frames m} {hp : P.Legal}

noncomputable def Read.exact (h : Read (sheet hp) f) : Snapshot hp :=
  snapshot hp f.payload h.payload

theorem Read.names (h : Read (sheet hp) f) (v : Fin m) :
    f.ticket.get v = h.exact.names v := rfl

theorem Read.index (h : Read (sheet hp) f) (v : Fin m) :
    f.advice.get v = h.exact.index v := rfl

end Rank2.UniformForest.Scan
