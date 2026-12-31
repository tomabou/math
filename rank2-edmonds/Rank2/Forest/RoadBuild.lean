import Rank2.Forest.BfsDecode
import Rank2.Forest.Forecast

/-! A common table of ancestor labels for the current partition.
Each column is computed from the parent table by repeated squaring,
then made available to the continuation by paid binary decoding. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Road
open PathCode Products Bfs.Device

variable {m d : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]

abbrev ListUp (m : ℕ) := Fin (levels m) → Fin m → Fin m

def result (p : Fin m → Fin m) : ListUp m := fun k => above p k.val

def columns (p : Fin m → Fin m) : Code A (Levels m (levels m)) :=
  .seq (.tab fun i => .addr (p i)) (jumps m (levels m))

def decode (m : ℕ) : Select (Both A (Levels m (levels m))) (ListUp m) :=
  Flow.collect fun n => Flow.collect fun i =>
    recoverSite (.atIdx (.atIdx .snd n) i)

def compile (p : Fin m → Fin m) : Select A (ListUp m) :=
  .keep (columns p) ((decode m).bind fun t => .send t .fst)

theorem power_ok (g : Gauge K) (p : Fin m → Fin m) (n : ℕ) :
    Meets ((power m n).run (height g) p) (above p n) (n*(m*5)) 0 := by
  induction n with
  | zero => exact ⟨rfl,Nat.zero_le _,le_rfl⟩
  | succ n ih =>
    rw [power,Nat.succ_mul]
    exact seq_meets ih (square_meets _)

theorem columns_ok (g : Gauge K) (x : A K) (p : Fin m → Fin m) :
    Meets ((columns p).run (height g) x) (result p)
      (m*3+levels m*(levels m*(m*5)+2)) 0 := by
  have hb : Meets ((Code.tab (A:=A) fun i => Code.addr (p i)).run (height g) x)
      p (m*3) 0 := by
    simpa only [Fintype.card_fin] using Code.tab_meets (w:=1) (b:=0)
      (p:=fun i => Code.addr (p i)) (h:=height g) (x:=x) (v:=p)
      (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have h := Code.tab_meets (p:=fun n : Fin (levels m) => power m n.val)
    (h:=height g) (v:=result p) (x:=p) (w:=levels m*(m*5)) (b:=0)
    fun n => (power_ok g p n.val).weaken (Nat.mul_le_mul_right _ n.isLt.le) le_rfl
  rw [Fintype.card_fin] at h
  exact seq_meets hb h

theorem decode_ok (g : Gauge K) (x : A K) (y : ListUp m) :
    Selects g (decode m) (x,y) (fun t => t = y)
      (levels m*(m*(depthBound m*8))) 0 := by
  let C := Both A (Levels m (levels m))
  let z (n : Fin (levels m)) (i : Fin m) : Code C (Site m) := .atIdx (.atIdx .snd n) i
  have ht (n : Fin (levels m)) (i : Fin m) :
      Meets ((z n i).run (height g) (x,y)) (y n i) 4 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr (n : Fin (levels m)) := Selects.collect (F:=fun i => recoverSite (z n i))
    (U:=fun i t => t = y n i) (v:=fun _ => depthBound m*8)
    (fun i => recoverSite_ok (ht n i))
  have ho := Selects.collect (F:=fun n => Flow.collect fun i => recoverSite (z n i))
    (U:=fun n t => ∀ i, t i = y n i) (v:=fun _ => ∑ _ : Fin m, depthBound m*8) hr
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at ho
  exact ho.change fun _ h => funext fun n => funext (h n)

def price (m : ℕ) := 18*width m*levels m*levels m

theorem compile_ok (g : Gauge K) (x : A K) (p : Fin m → Fin m) :
    Selects g (compile p) x (fun t => t = result p) (price m) 0 := by
  refine (Arrives.keep (columns_ok g x p)
    (Arrives.bind (b:=0) (v:=0) (decode_ok g x _) ?_)).weaken ?_ le_rfl
  · rintro t _ ⟨ht,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨ht,rfl⟩
  have hh : depthBound m ≤ levels m :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.le_add_left m 1)) _
  refine le_trans (b:=m*3+levels m*(levels m*(m*5)+2)+levels m*(m*(levels m*8)))
    (by simp only [Nat.add_zero]; gcongr) ?_
  unfold price width levels
  generalize Nat.log 2 (1+m) = l
  ring_nf
  omega

end Road
end Rank2.Forest
