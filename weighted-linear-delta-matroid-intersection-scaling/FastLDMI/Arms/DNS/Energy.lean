import FastLDMI.Arms.DNS.Discovery
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Bounding the two frontiers

Every axis is discovered at most once. Globally the proposal count
is bounded by the total length of the sparse adjacency lists, including
the reversed edges that start at roots.
-/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable {N : V → List V}
variable {c d r : List (V × V)}


def fuelPer (a : ℕ) := 6*(3*a+2)+1
def energy (s : Finset V) (a : ℕ) (F : V → Stamp V) (c d : List (V × V)) :=
  fuelPer a * (darkPart s F).card + 2*c.length + 3*d.length

def fuel (a m : ℕ) := (fuelPer a+2*(3*a+1))*m+1

theorem energy_initial (g : Sparse h B s root N a) (p : l.toFinset = s) (n : l.Nodup) :
    energy s a (initStamp root l).result (openEdges root N l).result [] < fuel a l.length := by
  have w : ∀ i ∈ l, i ∈ s := fun i y => p ▸ List.mem_toFinset.mpr y
  have k := (g.openEdges w).1
  have t : (darkPart s (initStamp root l).result).card ≤ l.length := by
    have z : s.card = l.length := p ▸ List.toFinset_card_of_nodup n
    exact (card_le_card (filter_subset _ _)).trans z.le
  have h := Nat.mul_le_mul_left (fuelPer a) t
  unfold energy fuel
  rw [add_mul,mul_assoc 2,List.length_nil]
  omega

theorem enter_dark (e : (F y).seen = false) (p : y ∈ s) (x : V) (n : ℕ) :
    (darkPart s (enter F x y n)).card+1 = (darkPart s F).card := by
  have h : insert y (darkPart s (enter F x y n)) = darkPart s F := by
    ext j
    by_cases d : j = y
    · subst j; simp [darkPart,p,e]
    simp [darkPart,d,enter]
  rw [← h,card_insert_of_notMem (by simp [darkPart])]

theorem energy_enter (e : (F y).seen = false) (p : y ∈ s) (x : V) (n : ℕ)
    (c d : List (V × V)) (w : (N y).length ≤ 3*a+1) :
    energy s a (enter F x y n) c (outgoing y (N y) d).result + (N y).length+1 ≤
      energy s a F ((x,y) :: c) d := by
  unfold energy
  rw [← enter_dark e p x n,Nat.mul_succ,outgoing_size,List.length_cons]
  unfold fuelPer
  omega



end FastLDMI.Arms.DNS
