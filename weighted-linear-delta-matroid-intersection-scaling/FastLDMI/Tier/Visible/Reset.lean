import FastLDMI.Tier.Pass.Busy
import FastLDMI.Tier.Trial.Pivot

/-! # Resetting one row and column, and copying a grid -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


variable {C : Sq K n} {v : Fin n}

def zeroCell (_ _ : Fin n) (_ : K) : Pulse K := ref 0

def clear (v : Fin n) (C : Sq K n) := do
  let u ← cons v []
  let l ← ref (ordinal n).indices
  let R ← Rectangular.edit zeroCell u l C
  Rectangular.edit zeroCell l u R

theorem clear_val (v : Fin n) (C : Sq K n) (i j : Fin n) :
    (clear v C).val i j = if i = v ∨ j = v then 0 else C i j := by
  have h : [v].Nodup := by simp
  simp only [clear,bind_val,Pulse.cons,ref_val,Rectangular.edit_val _ _ h (ordinal n).nodup,
    Rectangular.edit_val _ _ (ordinal n).nodup h,(ordinal n).contains,
    List.mem_singleton,true_and,and_true,zeroCell]
  split_ifs <;> tauto

theorem clear_alt (v : Fin n) (g : Alt C) : Alt (clear v C).val := by
  constructor
  · intro i; simp [clear_val,g.diag]
  intro i j
  by_cases a : i=v ∨ j=v
  · rw [clear_val,clear_val,if_pos a,if_pos (or_comm.mp a),neg_zero]
  rw [clear_val,clear_val,if_neg a,if_neg (mt or_comm.mp a),g.skew i j]

theorem clear_time (v : Fin n) (C : Sq K n) : (clear v C).time ≤ 28+n*74 := by
  have z (i j : Fin n) (u : K) : (zeroCell i j u).time ≤ 1 := le_rfl
  have p := Rectangular.edit_time z [v] (ordinal n).indices C
  have q := Rectangular.edit_time z (ordinal n).indices [v]
    (Rectangular.edit zeroCell [v] (ordinal n).indices C).val
  have b : (ordinal n).indices.length = n := ordinal_len _
  simp only [clear,bind_time,bind_val,Pulse.cons,ref_val,ref_time] at *
  simp only [b,List.length_cons,List.length_nil] at p q
  omega

def duplicate (C : Sq K n) := fill (ordinal n) (ordinal n) (Pulse.cell C)

omit [Field K] in
theorem duplicate_val (C : Sq K n) : (duplicate C).val = C := rfl

omit [Field K] in
theorem duplicate_time (C : Sq K n) :
    (duplicate C).time ≤ 6+n*(8+n*11) := by
  have a := fill_time (ordinal n) (ordinal n) (n:=7) (p:=Pulse.cell C) (fun _ _ => le_rfl)
  rwa [ordinal_len] at a

end
end FastLDMI.Tier.Visible
