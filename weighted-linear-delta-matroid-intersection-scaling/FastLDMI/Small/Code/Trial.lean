import FastLDMI.Small.Code.Whole

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


def atRotation (v : Axis V) (m : V → V) (S : V → Answer V K) (i j : V) := do
  let t ← read m i
  let s ← read m j
  let b ← equal v t s
  test b (fun _ => do
    let w ← read S t
    let R ← ref w.rotation
    cell R i j) fun _ => ref (0:K)

theorem atRotation_val (v : Axis V) (m : V → V) (S : V → Answer V K) (i j : V) :
    (atRotation v m S i j).val = rotate m S i j := by
  simp only [atRotation,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,cell_val,ref_val]; rfl

theorem atRotation_le (v : Axis V) (m : V → V) (S : V → Answer V K) (i j : V) :
    (atRotation v m S i j).time ≤ 32 := by
  simp only [atRotation,bind_time,test_time,Pulse.read,equal,ref_time,cell_time]
  split <;> decide

def testTerm (v : Axis V) (m : V → V) (S : V → Answer V K) (f : V → K) (j i : V) := do
  let a ← read f i
  let b ← atRotation v m S i j
  fmul a b

def prepare (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) (f : V → K) := do
  let g ← Rack.build v C
  let c ← collect v C
  Rack.store g fun j => fieldSum c (testTerm v m S f j)

theorem prepare_val (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) (f : V → K) :
    (prepare v C m S f).val = trial C m S f := by
  funext j
  simp only [prepare,bind_val,Rack.store_val (Rack.lists v C)]
  split
  · rename_i d
    rw [show (collect v C).val = listing v C from rfl,listed,trial,vecMul,dotProduct]
    simp only [testTerm,bind_val,Pulse.read,atRotation_val,fmul]
    rw [← sum_subset (subset_univ C) (f:=fun i => f i * cut C (rotate m S) i j) (by
      intro i _ x; simp [cut,x])]
    exact sum_congr rfl fun i w => by simp [cut,w,d]
  exact (trial_zero _ _ _ _ _ (by assumption)).symm

theorem prepare_le (v : Axis V) (C : Finset V) (m : V → V) (S : V → Answer V K) (f : V → K) :
    (prepare v C m S f).time ≤ 200*extent v C := by
  have t := Rack.build_le v C
  have b := collect_le v C
  have p (j : V) : (fieldSum (collect v C).val (testTerm v m S f j)).time ≤ 3+C.card*(40+9) := by
    rw [← len v C]
    apply Code.sum_le (n:=40)
    intro i
    simp only [testTerm,bind_time,Pulse.read,fmul]
    have := atRotation_le v m S i j
    omega
  have y := Rack.store_le (Rack.lists v C) p
  have w : C.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _
  simp only [prepare,bind_time,extent]
  nlinarith


end
end FastLDMI.Small.Code
