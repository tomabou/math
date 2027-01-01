import FastLDMI.TS2.Chip.Skeleton
import FastLDMI.Pulse.Sum

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

open Pulse (equal either neg either_val neg_val mask mask_val mask_le collect collect_le collect_val)

def outside (d : Axis V) (s : Slots V) (h i : V) := do
  let b ← read s.hub i
  let c ← equal d b h
  let z ← neg c
  let p ← equal d i h
  either z p

theorem outside_val (d : Axis V) (s : Slots V) (h i : V) :
    (outside d s h i).val ↔ i ∈ Rim s h := by
  simp only [outside,bind_val,either_val,neg_val,equal,decide_eq_true_eq,Pulse.read,mem_rim]

theorem outside_time (d : Axis V) (s : Slots V) (h i : V) :
    (outside d s h i).time ≤ 19 := by
  simp only [outside,bind_time,equal,Pulse.read,Pulse.neg,either,Pulse.test_time,ref_time]
  simp

def positions (d : Axis V) (p : V → Pulse Bool) := do
  let a ← mask d p
  collect d a

theorem positions_time {p : V → Pulse Bool} (d : Axis V) (l : ∀ i, (p i).time ≤ k) :
    (positions d p).time ≤ 8+d.len*(k+31) := by
  have m := mask_le d l
  have c := collect_le d (mask d p).val
  rw [positions,bind_time]
  linarith

theorem positions_val (d : Axis V) (p : V → Pulse Bool) :
    (positions d p).val = d.indices.filter fun i => (p i).val := by
  simp [positions,mask_val,collect_val]

theorem positions_nodup (d : Axis V) (p : V → Pulse Bool) :
    (positions d p).val.Nodup := by rw [positions_val];exact d.nodup.filter _

def rim (d : Axis V) (s : Slots V) (h : V) := positions d (outside d s h)
def arms (d : Axis V) (s : Slots V) (h : V) := positions d fun i => do
  let z ← outside d s h i
  neg z

theorem rim_time (d : Axis V) (s : Slots V) (h : V) :
    (rim d s h).time ≤ 8+d.len*50 := positions_time d (outside_time d s h)

theorem arms_time (d : Axis V) (s : Slots V) (h : V) :
    (arms d s h).time ≤ 8+d.len*54 := by
  apply positions_time (k:=23)
  intro i
  rw [bind_time]
  have t := outside_time d s h i
  simp only [Pulse.neg,Pulse.test_time,ref_time,ite_self]
  omega

theorem rim_val (d : Axis V) (s : Slots V) (h : V) :
    (rim d s h).val.toFinset = Rim s h := by
  ext i
  simp [rim,positions_val,d.contains,outside_val]

theorem arms_val (d : Axis V) (s : Slots V) (h : V) :
    (arms d s h).val.toFinset = (Rim s h)ᶜ := by
  ext i
  simp [arms,positions_val,d.contains,neg_val,outside_val]

theorem dense (d : Axis V) (s : Slots V) (h : V) : Dense s h (rim d s h).val.get := by
  refine ⟨fun i j t => (positions_nodup d (outside d s h)).get_inj_iff.mp t,?_⟩
  rw [←rim_val d]
  ext i
  simp [List.mem_iff_get]

theorem rim_len (d : Axis V) (s : Slots V) (h : V) :
    (rim d s h).val.length = (Rim s h).card := by
  rw [←rim_val d]
  exact (List.toFinset_card_of_nodup (positions_nodup d (outside d s h))).symm

end Chip

end
end FastLDMI.TS2
