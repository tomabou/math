import Rank2.UniformForest.Record

/-! Recover the two concrete vectors at the exact allocation bound
of the recorded route. Extraction makes two tree reads per vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}
open Run
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {I : Type} {F : Forest.Atlas m I} {P : Forest.Plan F} {hp : P.Legal}
    {f : Frames m} {x : Vector (Cell m) m}

open UniformDense (Post tick pass fill fillW fill_ok)

def extract (x : Vector (Cell m) m) (h : K → ℕ) :=
  (solve UnitW x).run h ()

theorem charges (x : Vector (Cell m) m) (h : K → ℕ) :
    let t := run (fun i => x.get i) h
    (extract x h).peak = t.peak ∧
    (extract x h).work ≤ (1024*t.work+(400*m+144))*rate t.work ∧
    Rep (K:=ℚ) t.work (Summary m) (extract x h).val t.val := by
  have hs := (solve UnitW x).ok h (x:=()) (y:=()) (N:=0) rfl
  have he := hs.rep
  have hw := hs.paid
  unfold Credit at hw
  rw [Nat.zero_add] at hw he
  exact ⟨hs.peak,hw,he⟩

def admission (h : K → ℕ) (x : Vector (Cell m) m) : Run (Frames m) :=
  let t := extract x h
  let r := unpack t.val
  ⟨r.val,t.work + 1024*(m+1) + r.work,max t.peak r.peak⟩

variable {N : ℕ} {z : Forest.Bfs.Sheet m} {y : Packet m}
  (h₀ : Rep (K:=ℚ) N (Summary m) y (readings (inspect z) (gather z (inspect z))))
include h₀
theorem readT (v : Fin m) :
    Post (getTicket y v) (rate (N)+4+20) 0
      (fun a => a = inspect z v) := by
  have h₁ := h₀.1
  have ht := h₁.2 v
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right (rate_read _ _ h₁.1) _) _,
    max_le (y.1.read_cost v).2.le le_rfl⟩
  exact ticket_eq ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

theorem readA (v : Fin m) :
    Post (getAdvice y v) (rate (N)+4+20) 0
      (fun a => a = gather z (inspect z) v) := by
  have h₁ := h₀.2
  have ht := h₁.2 v
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add_right (rate_read _ _ h₁.1) _) _,
    max_le (y.2.read_cost v).2.le le_rfl⟩
  exact advice_eq ht.1 (Prod.ext ht.2.1.1 ht.2.1.2) (Prod.ext ht.2.2.1 ht.2.2.2)


theorem extraction :
    let a := fillW m (rate N+4+20)
    Post (unpack y) (a+4+(a+4+6)) 0 (Read z) := by
  refine (fill_ok (f:=getTicket y) (readT h₀)).pass (b':=0) (w':=_) (fun t ht => ?_)
  exact (fill_ok (f:=getAdvice y) (readA h₀)).pass (b':=0) (w':=6)
    fun a ha => ⟨⟨ht,ha⟩,le_rfl,le_rfl⟩

end Rank2.UniformForest.Scan
