import FastLDMI.TS2.Strip.PairSeed
import FastLDMI.TS2.Strip.Charge

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}


def atom (K : Type) [Field K] (i j : V) := do
  let a ← Pulse.join (1:K) (0:K)
  let b ← Pulse.join (0:K) (1:K)
  let x ← Pulse.join i a
  let y ← Pulse.join j b
  let t ← Pulse.cons y []
  Pulse.cons x t

def tiny (K : Type) [Field K] (i j : V) (U : I → Finset V) (q : I) := do
  let d ← read U q
  let b ← Pulse.bit d i
  test b (fun _ => atom K i j) (fun _ => ref [])

def leaf (K : Type) [Field K] (d : Axis I) (i j : V) (U : I → Finset V) :=
  tab d (tiny K i j U)

theorem leaf_val (d : Axis I) (e : i ≠ j) (c : Clean h B {i,j}) (w : ∀ q, Whole h (U q)) :
    Solved B U {i,j} (leaf K d i j U).val := by
  intro q
  have a : (U q ∩ {i,j}).Nonempty → U q ∩ {i,j} = {i,j} := by
    intro n
    apply eq_of_subset_of_card_le inter_subset_right
    have t := ((w q).meet c.whole).even c.binary
    have b := card_pos.mpr n
    rw [card_pair e]
    omega
  have m : i ∈ U q ↔ (U q ∩ {i,j}).Nonempty := by
    refine ⟨fun u => ⟨i,mem_inter.mpr ⟨u,mem_insert_self ..⟩⟩,fun t => ?_⟩
    exact (mem_inter.mp ((a t).symm ▸ mem_insert_self i {j} : i ∈ U q ∩ {i,j})).1
  simp only [leaf,tab_val,tiny,bind_val,Pulse.read,Pulse.bit,test_val,decide_eq_true_eq]
  split
  · rename_i n
    rw [a (m.mp n)]
    exact pair_valid e c
  rename_i n
  rw [not_nonempty_iff_eq_empty.mp (mt m.mpr n)]
  exact vacant B

theorem leaf_time (K : Type) [Field K] (d : Axis I) (i j : V) (U : I → Finset V) :
    (leaf K d i j U).time ≤ 4 + d.len*48 := by
  apply tab_le (n:=44)
  intro q
  simp only [tiny,bind_time,Pulse.read,Pulse.bit,test_time,ref_time,atom,Pulse.join,Pulse.cons]
  split <;> decide

end Strip

end
end FastLDMI.TS2
