import Rank2.Large.Order
import Rank2.Large.Coverage
import Rank2.Large.PutMask

/-! Compute the full batch support explicitly. Read every group listed
by the fixed block, stream the two coordinates of each of its labels,
write their occupancy bits (overwriting duplicates), then scan that map. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Finset Code Run Flow
variable {K : Type} [Field K] [DecidableEq K] {W : Wire} {m a : ℕ}
  {p : Zones (Fin m)} {D : Finset (Fin m)}

def stream (p : Zones (Fin m)) (l : List (Fin m)) : List (Line m) :=
  l.flatMap fun i => (Online.ordered (p.group i)).flatMap fun j => (List.finRange 2).map (Prod.mk j)

theorem stream_set (p : Zones (Fin m)) (D : Finset (Fin m)) :
    (stream p (Online.ordered D)).toFinset = covered p D := by
  ext ⟨i,j⟩
  simp [stream,covered,Zones.cover]

theorem stream_size (hp : p.Valid a) (l : List (Fin m)) :
    (stream p l).length ≤ l.length*(a*2) := by
  induction l with
  | nil => simp [stream]
  | cons i l ih =>
    have hm : ((Online.ordered (p.group i)).flatMap fun j =>
        (List.finRange 2).map (Prod.mk j)).length = (p.group i).card*2 := by
      rw [← Online.length_ordered (p.group i)]
      generalize (Online.ordered (p.group i)) = v
      induction v <;> simp_all [Nat.succ_mul,Nat.add_comm]
    rw [stream,List.flatMap_cons,List.length_append,hm,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (hp.size i))

def upload (p : Zones (Fin m)) (D : Finset (Fin m)) : Flow W W (Finset (Line m)) :=
  (PutMask.extractSet .arg).runOn (PutMask.writeAll (stream p (Online.ordered D)))

def uploadCost (m a : ℕ) := m*(a*6+14)

theorem upload_ok (hp : p.Valid a) (D : Finset (Fin m)) (h : K → ℕ) (x : W K) :
    Holds (upload p D) h x x (covered p D) (uploadCost m a) 0 := by
  have hb := PutMask.writeAll_ok (stream p (Online.ordered D)) h x
  rw [stream_set] at hb
  have hv : Meets ((Code.arg : Code (PutMask.Map (Line m)) _).run h
      (PutMask.bits (covered p D))) (PutMask.bits (covered p D)) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs := (PutMask.extractSet_ok hv).runOn hb
  have ht := stream_size hp (Online.ordered D)
  rw [Online.length_ordered] at ht
  have hh := ht.trans (Nat.mul_le_mul_right _ (card_finset_fin_le D))
  exact hs.weaken (by rw [line_size,uploadCost,Nat.mul_add,←Nat.mul_assoc]
                      rw [← Nat.mul_assoc] at hh;omega) le_rfl

end Rank2.Large.Site
