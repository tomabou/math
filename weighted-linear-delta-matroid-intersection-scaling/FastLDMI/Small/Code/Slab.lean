import FastLDMI.Small.Branch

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


open Rack Redo

variable {g : Guide V} {F : V → Pulse K} {R : Finset W} {o : W → V → Pulse K}

theorem key_sum (w : Lists g C) {T : Type} [AddCommMonoid T] (φ : V → T) :
    (∑ i, φ (g.keys i)) = ∑ i ∈ C, φ i := by
  let k : Fin g.len → C := fun i => ⟨g.keys i,w.member i⟩
  have t : Function.Bijective k := by
    apply (Fintype.bijective_iff_surjective_and_card k).mpr
    refine ⟨?_,by simp [w.length]⟩
    intro i
    obtain ⟨j,_,d⟩ := w.good i i.property
    exact ⟨j,Subtype.ext d⟩
  apply sum_bij (fun i _ => g.keys i) (fun _ _ => w.member _)
    (fun _ _ _ _ d => t.1 (Subtype.ext d)) _ (fun _ _ => rfl)
  intro i a
  obtain ⟨j,_,d⟩ := w.good i a
  exact ⟨j,mem_univ _,d⟩

theorem datum_pay (g : Guide V) (F : V → Pulse K) (i : Fin g.len) :
    (datum g F i.castSucc).time ≤ (F (g.keys i)).time + 16 := by
  obtain ⟨j,w⟩ := i
  simp only [datum,bind_time,restrict_time,restrict_val,Fin.val_castSucc,dif_pos w,
    Pulse.cases,Pulse.read]
  omega

theorem datum_out (g : Guide V) (F : V → Pulse K) :
    (datum g F (Fin.last g.len)).time ≤ 16 := by
  simp only [datum,bind_time,restrict_time,restrict_val,Fin.val_last,dif_neg (lt_irrefl _),
    Pulse.cases,ref_time]
  omega

theorem row_pay (w : Lists g C) (F : V → Pulse K) :
    (store g F).time ≤ 32*(C.card+1) + ∑ i ∈ C, (F i).time := by
  simp only [store,bind_time,Line.publish_time,tab_time,slots_len,Fin.sum_univ_castSucc]
  have d := sum_le_sum (s:=univ) fun i _ => datum_pay g F i
  rw [sum_add_distrib,key_sum w (fun i => (F i).time),sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at d
  have := w.length
  have := datum_out g F
  omega

def slab (w : Axis W) (v : Axis V) (R : Finset W) (C : Finset V)
    (o : W → V → Pulse K) := do
  let g ← build v C
  let z ← tab v (fun _ => ref (0:K))
  let A ← tab w fun i => do
    let b ← bit R i
    test b (fun _ => store g (o i)) (fun _ => ref z)
  ref (Matrix.of A)

theorem slab_val (w : Axis W) (v : Axis V) (R : Finset W) (C : Finset V)
    (o : W → V → Pulse K) (i : W) (j : V) :
    (slab w v R C o).val i j = if i ∈ R ∧ j ∈ C then (o i j).val else 0 := by
  simp only [slab,bind_val,tab_val,bit,ref_val,Matrix.of_apply,test_val,decide_eq_true_eq]
  split_ifs <;> simp_all only [store_val (lists v C),if_true,if_false,not_false_eq_true] <;> grind

theorem slab_le (w : Axis W) (v : Axis V) (R : Finset W) (C : Finset V)
    (o : W → V → Pulse K) :
    (slab w v R C o).time ≤ 90*(v.len+w.len+1+R.card*C.card) +
      ∑ i ∈ R, ∑ j ∈ C, (o i j).time := by
  have k (g : Guide V) (a : Lists g C) (z : V → K) :
      (tab w fun i => do
        let b ← bit R i
        test b (fun _ => store g (o i)) (fun _ => ref z)).time ≤
        47*w.len+4+32*R.card*C.card+∑ i ∈ R, ∑ j ∈ C, (o i j).time := by
    apply le_trans (tab_bound w (fun i => 7 + if i ∈ R then
      32*(C.card+1)+∑ j ∈ C, (o i j).time else 0) ?_)
    · rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,← w.length_eq]
      have u : R.card ≤ w.len := by rw [w.length_eq]; exact card_le_univ _
      nlinarith
    intro i
    simp only [bind_time,bit,test_time,decide_eq_true_eq,ref_time]
    have := row_pay a (o i)
    split <;> omega
  have g := k _ (lists v C) (tab v fun _ => ref (0:K)).val
  rw [Nat.mul_assoc 32] at g
  have := build_le v C
  have := tab_le v (p:=fun _ => ref (0:K)) (n:=1) (fun _ => le_rfl)
  simp only [slab,bind_time,ref_time]; omega


end
end FastLDMI.Small.Code
