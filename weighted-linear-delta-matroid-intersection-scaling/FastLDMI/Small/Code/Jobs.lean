import FastLDMI.Small.Code.Bill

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


abbrev Worker (V K : Type) :=
  Finset V → V → (V → ℤ) → Twig V K → Pulse (Answer V K)

def tables (v : Axis V) (C : Finset V) (m : V → V) (J : Finset V) :=
  batch v J [] fun i => do
    let D ← sub v C m i
    collect v D

theorem tables_val (v : Axis V) (C : Finset V) (m : V → V) :
    (tables v C m (sons C m)).val = bank v C m := by
  funext i
  rw [tables,batch_val,bind_val,sub_val]; rfl

theorem tables_le (v : Axis V) (C : Finset V) (m : V → V) (J : Finset V) :
    (tables v C m J).time ≤ 12*(v.len+1)+60*(v.len+1)*J.card := by
  apply le_trans (batch_le ..)
  apply Nat.add_le_add_left
  have b : (∑ _i ∈ J, 60*(v.len+1)) = 60*(v.len+1)*J.card := by
    rw [sum_const,smul_eq_mul,mul_comm]
  rw [← b]
  apply sum_le_sum
  intro i _
  apply le_trans (block (sub_le v C m i) fun t => collect_le v t)
  omega

def dummy (x : Store V K) := Answer.mk x x.B .quiet

def job (v : Axis V) (C : Finset V) (x : Store V K) (a : Worker V K) (i : V) := do
  let E ← sub v C x.m i
  let q ← ref x.q
  let t ← read x.nodes i
  a E i q t

def jobs (v : Axis V) (C : Finset V) (x : Store V K) (J : Finset V) (a : Worker V K) := do
  let b ← ref x.B
  let t ← ref (Story.quiet : Story V K)
  let w ← ref (Answer.mk x b t)
  batch v J w (job v C x a)

theorem jobs_val (v : Axis V) (C : Finset V) (x : Store V K) (J : Finset V) (a : Worker V K)
    (i : V) (y : i ∈ J) :
    (jobs v C x J a).val i = (a (part C x.m i) i x.q (x.nodes i)).val := by
  simp only [jobs,job,bind_val,batch_val,ref_val,Pulse.read,sub_val,if_pos y]

theorem jobs_le (v : Axis V) (C : Finset V) (x : Store V K) (J : Finset V) (a : Worker V K)
    (k : ∀ i ∈ J, (a (part C x.m i) i x.q (x.nodes i)).time ≤ bill v (part C x.m i) B) :
    (jobs v C x J a).time ≤ 18*(v.len+1)+40*(v.len+1)*J.card+∑ i ∈ J, bill v (part C x.m i) B := by
  have h : (∑ i ∈ J, (job v C x a i).time) ≤
      ∑ i ∈ J, (40*(v.len+1)+bill v (part C x.m i) B) := by
    apply sum_le_sum
    intro i d
    simp only [job,bind_time,bind_val,sub_val,ref_time,ref_val,Pulse.read]
    have := k i d
    have := sub_le v C x.m i
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm J.card] at h
  have := batch_le v J (dummy x) (job v C x a)
  unfold dummy at *
  simp only [jobs,bind_time,ref_time,ref_val]
  omega


end
end FastLDMI.Small.Code
