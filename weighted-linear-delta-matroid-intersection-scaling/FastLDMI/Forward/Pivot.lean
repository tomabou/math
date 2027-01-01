import FastLDMI.Forward.Number
import FastLDMI.Forward.Rate

/-! # Principal pivot, including compaction and coordinate copies -/
open Matrix Finset LDMI
namespace FastLDMI.Forward
open MM MM.Schur Pulse Redo
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {n : ℕ} {X Y : Matrix V V K} {D : Finset V} {v : Axis V}
  {B C S U ε : ℝ} {N M u a H : ℕ} {g : Kernels}

def flags (p : Fin n → V) (D : Finset V) :=
  tab (slots n) fun i => do
    let j ← read p i
    bit D j

omit [Fintype V] in
theorem flags_time (p : Fin n → V) (D : Finset V) :
    (flags p D).time ≤ 4+n*11 := by
  refine (tab_le (slots n) (n:=7) ?_).trans (by rw [slots_len])
  exact fun _ => le_rfl

def byIndex (v : Axis V) (e : V ≃ Fin n) (g : Kernels) (X : Matrix V V K) (D : Finset V) := do
  let p ← ref e.symm
  let A ← reindex (slots n) p X
  let l ← flags p D
  let w ← ref g.wide
  let b ← ref g.menu
  let z ← invoke (compressed w b l A)
  let Y ← Pulse.snd z
  reindex v e Y

def Done (X : Matrix V V K) (D : Finset V) (Y : Matrix V V K) :=
  Alt Y ∧ Pivot X D Y

theorem byIndex_spec (r : Scale g ε S U B C n n N H M u a)
    (t : Alt X) (h : Reg X D) (v : Axis V) (e : V ≃ Fin n) (mode : Adapt.Mode) :
    (byIndex v e g X D).Ensures (Done X D)
      (66*(n+1)^2+pivotCost B C ε N n D.card M u mode) := by
  have b := r.bank
  let A := X.submatrix e.symm e.symm
  have c := compressed_valid b.schur.good b.menu.good (indices e D) A
  have z := compressed_le b.schur.good b.menu.good (indices e D) A
  have l : D.card ≤ n := (card_le_univ _).trans_eq
    ((Fintype.card_congr e).trans (Fintype.card_fin _))
  rw [selected_card] at z
  have q := z.trans (pivot_bound r l K mode)
  have i := reindex_le (slots n) e.symm X
  have f := flags_time e.symm D
  have u' := reindex_le v e (compressed g.wide g.menu (indices e D) A).value.2
  rw [size v e] at u'
  rw [slots_len] at i
  have m := conclude e t h c
  have p : (flags e.symm D).val = indices e D := rfl
  have x : (reindex (slots n) e.symm X).val = A := rfl
  simp only [Ensures,byIndex,bind_val,bind_time,ref_val,ref_time,p,x,invoke_val,invoke_time,
    Pulse.snd]
  exact ⟨m,by linarith only [i,f,u',q,show 0 ≤ n^2 by omega,show 0 ≤ n by omega]⟩

def numbering (v : Axis V) :=
  (ref v.indices).verified (P:=fun l => l.Perm v.indices) (List.Perm.refl _)
    (OrderTape.arrays v)

omit [Fintype V] in
theorem numbering_le (v : Axis V) : (numbering v).time ≤ 2+24*(v.len+1)^2 := by
  rw [numbering,verified_time]
  exact Nat.add_le_add_left (OrderTape.arrays_time v _ _) 2

def pivot (v : Axis V) (g : Kernels) (X : Matrix V V K) (D : Finset V) := do
  let e ← numbering v
  byIndex v e g X D

theorem pivot_spec (r : Scale g ε S U B C v.len v.len N H M u a)
    (t : Alt X) (h : Reg X D) (mode : Adapt.Mode) :
    (pivot v g X D).Ensures (Done X D)
      (96*(v.len+1)^2+pivotCost B C ε N v.len D.card M u mode) := by
  unfold pivot
  apply Ensures.mono (n:=2+24*(v.len+1)^2+1+
    (66*(v.len+1)^2+pivotCost B C ε N v.len D.card M u mode))
  · apply after_time (numbering_le v)
    exact byIndex_spec r t h v _ mode
  linarith [show 0 < (v.len+1)^2 by positivity]

end
end FastLDMI.Forward
