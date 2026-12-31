import Rank2.UniformForest.Solve
import Rank2.UniformDense.Fill

/-! The sparse graph packet uses no field operations. Instantiate its
wire interpreter once at a fixed field. Building the two finite ranges
and forcing recursive thunks is included in a linear allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}
open UniformDense (Post tick pass fill fillW fill_ok)
variable {x : Vector (Cell m) m} {N : ℕ}

abbrev Packet (m : ℕ) := Storage (Summary m) ℚ
def allowance (m : ℕ) := 390*m+3

def execute (x : Vector (Cell m) m) : Run (Packet m) :=
  UniformDense.tick (1024*(m+1)) ((solve UnitW x).run (height (K:=ℚ) none) ())

def Actual (x : Vector (Cell m) m) (y : Packet m) :=
  let z := fun v => x.get v
  Rep (K:=ℚ) (allowance m) (Summary m) y (readings (inspect z) (gather z (inspect z)))

def time (m : ℕ) := 1024*(m+1) + (1024*allowance m+(400*m+144))*rate (allowance m)

theorem execute_ok (x : Vector (Cell m) m) :
    Post (execute x) (time m) 0 (Actual x) := by
  let g := (none : Gauge ℚ)
  let z := fun v => x.get v
  have hs := (solve UnitW x).ok (height g) (x:=()) (y:=()) (N:=0) rfl
  obtain ⟨hv,hw,hp⟩ := solve_ok (A:=UnitW) g z ()
  have hx := hs.rep
  change Rep (K:=ℚ) (0+((Device.solve (A:=UnitW) z).run (height g) ()).work) (Summary m)
    _ ((Device.solve (A:=UnitW) z).run (height g) ()).val at hx
  rw [hv,Nat.zero_add] at hx
  refine ⟨hx.mono hw,Nat.add_le_add_left ?_ _,hs.peak.le.trans hp⟩
  have hu := hs.paid
  unfold Credit at hu
  rw [Nat.zero_add] at hu
  exact hu.trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)
    (rate_mono hw))

def getTicket (y : Packet m) (v : Fin m) : Run (Ticket m) :=
  pass (y.1.read v) fun t => .step ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩ 20

def getAdvice (y : Packet m) (v : Fin m) : Run (Advice m) :=
  pass (y.2.read v) fun t => .step ⟨t.1,t.2.1,t.2.2⟩ 20

theorem ticket_eq {a b : Ticket m} (hs : a.seen = b.seen) (hr : a.root = b.root)
    (hp : a.parent = b.parent) (hd : a.depth = b.depth) : a = b := by
  cases a;cases b;simp_all

theorem advice_eq {a b : Advice m} (hk : a.keep = b.keep)
    (hl : a.locked = b.locked) (ho : a.outer = b.outer) : a = b := by
  cases a;cases b;simp_all

variable {y : Packet m} (h : Actual x y)
include h

theorem getTicket_ok (v : Fin m) :
    Post (getTicket y v) (rate (allowance m)+4+20) 0
      (fun a => a = inspect (fun i => x.get i) v) := by
  have h₁ := h.1
  have ht := h₁.2 v
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right (rate_read _ _ h₁.1) _) _,
    max_le (y.1.read_cost v).2.le le_rfl⟩
  exact ticket_eq ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

theorem getAdvice_ok (v : Fin m) :
    let z := fun i => x.get i
    Post (getAdvice y v) (rate (allowance m)+4+20) 0
      (fun a => a = gather z (inspect z) v) := by
  have h₁ := h.2
  have ht := h₁.2 v
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right (rate_read _ _ h₁.1) _) _,
    max_le (y.2.read_cost v).2.le le_rfl⟩
  exact advice_eq ht.1 (Prod.ext ht.2.1.1 ht.2.1.2) (Prod.ext ht.2.2.1 ht.2.2.2)

end Rank2.UniformForest.Scan
