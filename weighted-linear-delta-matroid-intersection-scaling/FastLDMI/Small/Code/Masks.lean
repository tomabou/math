import FastLDMI.Small.Code.Rest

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


def chooseMask (v : Axis V) (C : Finset V) (m : V → V) (h : V → V) :=
  mask v fun i => do
    let a ← read m i
    let b ← read h i
    let t ← equal v a b
    let g ← bit C i
    both g t

theorem choose_val (v : Axis V) (C : Finset V) (m h : V → V) :
    (chooseMask v C m h).val = C.filter fun i => m i = h i := by
  ext i
  simp only [chooseMask,mask_val,Axis.mem_bits,bind_val,Pulse.read,bit,equal,both_val,
    Bool.and_eq_true,decide_eq_true_eq,mem_filter]

theorem choose_le (v : Axis V) (C : Finset V) (m h : V → V) :
    (chooseMask v C m h).time ≤ 4+v.len*(20+4) := by
  apply mask_le (n:=20)
  intro i
  simp only [bind_time,equal,Pulse.read,bit,Grove.Code.both_time]
  decide

def sub (v : Axis V) (C : Finset V) (m : V → V) (h : V) := do
  let f ← tab v fun _ => ref h
  chooseMask v C m f

def roots (v : Axis V) (C : Finset V) (m : V → V) := do
  let f ← tab v fun i => ref i
  chooseMask v C m f

theorem sub_val (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (sub v C m h).val = part C m h := by rw [sub,bind_val,choose_val]; rfl

theorem roots_val (v : Axis V) (C : Finset V) (m : V → V) :
    (roots v C m).val = sons C m := by rw [roots,bind_val,choose_val]; rfl

theorem sub_le (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (sub v C m h).time ≤ 30*(v.len+1) := by
  apply le_trans (block (tab_le (n:=1) v (p:=fun _ => ref h) (fun _ => le_rfl)) fun f =>
    choose_le v C m f)
  omega

theorem roots_le (v : Axis V) (C : Finset V) (m : V → V) :
    (roots v C m).time ≤ 30*(v.len+1) := by
  apply le_trans (block (tab_le (n:=1) v (p:=fun i => ref i) (fun _ => le_rfl)) fun f =>
    choose_le v C m f)
  omega

def active (v : Axis V) (C D : Finset V) := do
  let a ← countOn v C (bit D)
  lt 0 a

theorem active_val (v : Axis V) (C D : Finset V) :
    (active v C D).val ↔ ∃ i ∈ C, i ∈ D := by
  simp only [active,bind_val,countOn_val,Pulse.lt,bit,decide_eq_true_eq,card_pos,Finset.Nonempty,
    mem_filter]

theorem active_le (v : Axis V) (C D : Finset V) : (active v C D).time ≤ 24*(v.len+1) := by
  have := countOn_le v C (f:=bit D) (n:=3) (fun _ => le_rfl)
  simp only [active,bind_time,Pulse.lt]; omega

variable {I : Type}
def batch (v : Axis V) (D : Finset V) (z : I) (p : V → Pulse I) :=
  tab v fun i => do
    let t ← bit D i
    test t (fun _ => p i) fun _ => ref z

theorem batch_val (v : Axis V) (D : Finset V) (z : I) (p : V → Pulse I) (i : V) :
    (batch v D z p).val i = if i ∈ D then (p i).val else z := by
  simp only [batch,tab_val,bind_val,bit,test_val,decide_eq_true_eq,ref_val]

theorem batch_le (v : Axis V) (D : Finset V) (z : I) (p : V → Pulse I) :
    (batch v D z p).time ≤ 12*(v.len+1)+∑ i ∈ D, (p i).time := by
  apply le_trans (Rack.tab_bound v (fun i => 8 + if i ∈ D then (p i).time else 0) ?_)
  · rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      smul_eq_mul,card_univ,← v.length_eq]
    omega
  intro i
  simp only [bind_time,test_time,bit,ref_time,decide_eq_true_eq]; split <;> omega


end
end FastLDMI.Small.Code
