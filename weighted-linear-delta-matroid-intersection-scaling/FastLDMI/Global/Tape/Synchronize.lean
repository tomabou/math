import FastLDMI.Global.Tape.Gram

/-! # Maintaining both orientations by overwriting the affected entries only -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {Y : Finset U} {x y j : U} {D : List U}
    {X Z Z' J : Matrix U U K}

def row (X : Matrix U U K) (j : U) (D : List U) (t : U → K) :=
  roll D ref t (fun i b => do
    let x ← Pulse.cell X i j
    put b i x)

theorem row_val (X : Matrix U U K) (j : U) (D : List U) (t : U → K) (i : U) :
    (row X j D t).val i = if i ∈ D then X i j else t i := by
  induction D with
  | nil => simp [row,roll]
  | cons x D ih =>
    change Function.update (row X j D t).val x (X x j) i = _
    by_cases e : i = x
    · subst i; simp
    rw [Function.update_of_ne e,ih]
    simp [e]

theorem row_le (X : Matrix U U K) (j : U) (D : List U) (t : U → K) :
    (row X j D t).time ≤ 3+D.length*19 :=
  roll_le (n:=1) (m:=12) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

def sync (e : Axis U) (Y : Finset U) (X Z : Matrix U U K) := do
  let D ← collect e Y
  let A ← tab e fun j => do
    let t ← Pulse.read Z j
    row X j D t
  ref (Matrix.of A)

theorem sync_val (e : Axis U) (Y : Finset U) (X Z : Matrix U U K)
    (h : ∀ i ∉ Y, ∀ j, X i j = Z j i) : (sync e Y X Z).val = Xᵀ := by
  ext j i
  simp only [sync,bind_val,ref_val,tab_val,of_apply,collect_val,row_val,transpose_apply,
    List.mem_filter,e.contains,true_and,decide_eq_true_eq,Pulse.read]
  split
  · rfl
  exact (h i (by assumption) j).symm

theorem sync_le (e : Axis U) (Y : Finset U) (X Z : Matrix U U K) :
    (sync e Y X Z).time ≤ 3+e.len*27+1+(4+e.len*(4+(3+Y.card*19)+4)+1+1) := by
  have z : (collect e Y).val.length = Y.card := by
    have h : (collect e Y).val.toFinset = Y := by
      ext i; simp [collect_val,e.contains]
    have p : (collect e Y).val.Nodup := by rw [collect_val]; exact e.nodup.filter _
    exact (List.toFinset_card_of_nodup p).symm.trans (congrArg Finset.card h)
  simp only [sync,bind_time,ref_time]
  refine Nat.add_le_add (Nat.add_le_add_right (collect_le ..) _) (Nat.add_le_add_right
    (Nat.add_le_add_right (tab_le e ?_) _) _)
  intro j
  rw [bind_time,← z]
  exact Nat.add_le_add_left (row_le ..) _

end
end FastLDMI.Global.Tape
