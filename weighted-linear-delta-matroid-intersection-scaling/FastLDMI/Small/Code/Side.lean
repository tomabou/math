import FastLDMI.Small.Code.Scalar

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


variable {o : V → V → Pulse K} {v : Axis V} {b : Bed V K}

def agrees (C : Finset V) (m : V → V) (L : Matrix V V K) (o : V → V → Pulse K) :=
  ∀ i ∈ C, ∀ j ∈ C, m i ≠ m j → (o i j).val = L i j

def bank (v : Axis V) (C : Finset V) (m : V → V) (i : V) :=
  if i ∈ sons C m then listing v (part C m i) else []

def sideCell (v : Axis V) (m : V → V) (S : V → Answer V K) (w : V → List V)
    (o : V → V → Pulse K) (i j : V) := do
  let s ← read m i
  let t ← read m j
  let b ← equal v s t
  test b (fun _ => ref (0:K)) fun _ => do
    let h ← read w t
    let x ← read S t
    let R ← ref x.rotation
    fieldSum h fun k => do
      let a ← o i k
      let c ← cell R k j
      fmul a c

theorem local_mul (L : Matrix V V K) (S : V → Answer V K) (m : V → V)
    (i : V) (b : j ∈ C) :
    (L * cut C (rotate m S)) i j =
      ∑ k ∈ part C m (m j), L i k * (S (m j)).rotation k j := by
  rw [Matrix.mul_apply,← sum_subset (subset_univ (part C m (m j))) (by
    intro k _ n
    have y : cut C (rotate m S) k j = 0 := by
      by_cases z : k ∈ C
      · have a : m k ≠ m j := by intro d; exact n (mem_part.mpr ⟨z,d⟩)
        simp [cut,rotate,blockMap,z,b,a]
      simp [cut,z]
    exact mul_eq_zero_of_right _ y)]
  refine sum_congr rfl fun k t => ?_
  obtain ⟨p,d⟩ := mem_part.mp t
  simp [cut,p,b,rotate,blockMap,d]

theorem sideCell_val (v : Axis V) (z : Surface P (inside C) b M)
    (a : agrees C b.m L o) (S : V → Answer V K) :
    agrees C b.m (L * cut C (rotate b.m S)) (sideCell v b.m S (bank v C b.m) o) := by
  intro i p j d w
  simp only [sideCell,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,if_neg w,ref_val,
    bank,if_pos (source z d),listed,cell_val,fmul]
  rw [local_mul _ _ _ _ d]
  refine sum_congr rfl fun k t => ?_
  obtain ⟨g,h⟩ := mem_part.mp t
  rw [a i p k g (by rwa [h])]

theorem sideCell_le (v : Axis V) (C : Finset V) (m : V → V)
    (S : V → Answer V K) (k : ∀ i j, (o i j).time ≤ 7) (i j : V) :
    (sideCell v m S (bank v C m) o i j).time ≤ 40 +
      30*(if m i = m j then 0 else (part C m (m j)).card) := by
  simp only [sideCell,bind_time,bind_val,Pulse.read,equal,test_time,decide_eq_true_eq,
    ref_time,ref_val]
  split
  · decide
  have y := sum_le (bank v C m (m j)) (F:=fun b => do
    let a ← o i b
    let c ← cell (S (m j)).rotation b j
    fmul a c) (n:=20) (by
      intro b
      simp only [bind_time,cell_time,fmul]
      have := k i b
      omega)
  have u : (bank v C m (m j)).length ≤ (part C m (m j)).card := by
    unfold bank; split <;> simp [len]
  omega


end
end FastLDMI.Small.Code
