import FastLDMI.Tier.Install.Seal

/-! # Reading selected coordinates one by one -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {z : Bin V K} {b : Bed V K} {c : V → Twig V K}


def restrictFee (d : Finset V) (w : V → ℤ) (i : V) := do
  let a ← bit d i
  test a (fun _ => read w i) (fun _ => ref 0)

def fee (r : Axis V) (d : Finset V) (w : V → ℤ) :=
  roll r.indices (restrictFee d w) 0 intAdd

def delta (r : Axis V) (a b : Finset V) :=
  mask r fun i => do
    let x ← bit a i
    let y ← bit b i
    Pulse.xor x y

omit [Fintype V] in
theorem restrictFee_val (d : Finset V) (w : V → ℤ) (i : V) :
    (restrictFee d w i).val = if i ∈ d then w i else 0 := by
  simp [restrictFee,bit,test_val,Pulse.read]

theorem fee_val (r : Axis V) (d : Finset V) (w : V → ℤ) :
    (fee r d w).val = ∑ i ∈ d, w i := by
  have e : r.indices.toFinset = univ := by ext; simp [r.contains]
  have f : ∑ i ∈ d, w i = (r.indices.map (fun i => if i ∈ d then w i else 0)).sum := by
    rw [←List.sum_toFinset _ r.nodup,e,←sum_filter]
    simp
  rw [f,fee,roll_val]
  generalize r.indices = b
  induction b with
  | nil => rfl
  | cons i b ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons,restrictFee_val,ih]; rfl

omit [Fintype V] in
theorem fee_time (r : Axis V) (d : Finset V) (w : V → ℤ) :
    (fee r d w).time ≤ 3+r.len*20 := by
  apply roll_le r.indices (n:=11) (m:=3)
  · intro i
    simp only [restrictFee,bind_time,bit,test_time,Pulse.read,ref_time]
    split <;> decide
  intro i j; exact le_rfl

omit [Fintype V] in
theorem delta_val (r : Axis V) (a b : Finset V) :
    (delta r a b).val = a ∆ b := by
  ext i
  by_cases y : i ∈ a <;> by_cases z : i ∈ b <;>
    simp [delta,mask_val,Axis.mem_bits,bit,Pulse.xor,mem_symmDiff,y,z]

omit [Fintype V] in
theorem delta_time (r : Axis V) (a b : Finset V) :
    (delta r a b).time ≤ 4+r.len*15 :=
  mask_le r (n:=11) fun _ => le_rfl


end
end FastLDMI.Tier.Install
