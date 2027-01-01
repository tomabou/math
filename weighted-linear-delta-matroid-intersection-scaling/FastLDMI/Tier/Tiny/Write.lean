import FastLDMI.Tier.Tiny.Payment

/-! # Writing the affected rows and columns using only scalar accesses -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Pulse

def overwrite (r : Axis V) (l : List V) (X : Matrix V V K) (p : V → V → Pulse K) := do
  let rows ← tab r fun i => do
    let y ← read X i
    edit l y fun j _ => p i j
  ref (Matrix.of rows)

theorem overwrite_le (r : Axis V) (l : List V) (X : Matrix V V K)
    {p : V → V → Pulse K} (t : ∀ i j, (p i j).time ≤ n) :
    (overwrite r l X p).time ≤ 6 + r.len * (11 + l.length*(n+16)) := by
  rw [overwrite,bind_time,ref_time]
  have s (i : V) : ((read X i) >>= fun y => edit l y fun j _ => p i j).time ≤
      7 + l.length*(n+16) := by
    rw [bind_time]
    have q := edit_le (p:=fun j (_:K) => p i j) (fun j _ => t i j) l (X i)
    simp only [Pulse.read]; omega
  have e := tab_le r s
  rw [Nat.add_right_comm 7,show 7+4=11 from rfl] at e
  omega

theorem overwrite_val (r : Axis V) {l : List V} (d : l.Nodup) (X : Matrix V V K)
    (p : V → V → Pulse K) (i j : V) :
    (overwrite r l X p).val i j = if j ∈ l then (p i j).val else X i j :=
  edit_val d (X i) (fun j _ => p i j) j

variable {E : Matrix (V ⊕ V) V K}

def rowWrite (r : Axis V) (l : List V) (X : Matrix V V K) (E : Matrix (V ⊕ V) V K) :=
  edit l X fun i _ => tab r fun j => do
    let z ← Pulse.cell E (inl j) i
    fneg z

theorem rowWrite_le (r : Axis V) (l : List V) (X : Matrix V V K) (E : Matrix (V ⊕ V) V K) :
    (rowWrite r l X E).time ≤ 3 + l.length*(4+r.len*14+16) := by
  apply edit_le
  exact fun i _ => tab_le r (n:=10) (fun _ => le_rfl)

def bothWrite (r : Axis V) (l : List V) (X : Matrix V V K) (E : Matrix (V ⊕ V) V K) := do
  let y ← rowWrite r l X E
  overwrite r l (Matrix.of y) fun i j => Pulse.cell E (inl i) j

theorem bothWrite_val (r : Axis V) {l : List V} (d : l.Nodup)
    (X : Matrix V V K) (E : Matrix (V ⊕ V) V K) (i j : V) :
    (bothWrite r l X E).val i j =
      if j ∈ l then E (inl i) j else if i ∈ l then -E (inl j) i else X i j := by
  rw [bothWrite,bind_val,overwrite_val r d]
  simp only [Matrix.of_apply,rowWrite,edit_val d,ite_apply]
  rfl

theorem bothWrite_le (r : Axis V) (l : List V) (X : Matrix V V K) (E : Matrix (V ⊕ V) V K) :
    (bothWrite r l X E).time ≤ 3+l.length*(4+r.len*14+16)+1+
      (6+r.len*(11+l.length*23)) :=
  Nat.add_le_add (Nat.add_le_add_right (rowWrite_le r l X E) 1)
    (overwrite_le r _ _ (n:=7) (fun _ _ => le_rfl))

theorem collect_card (r : Axis V) (C : Finset V) :
    (collect r C).val.Nodup ∧ (∀ i, i ∈ (collect r C).val ↔ i ∈ C) ∧
      (collect r C).val.length = C.card := by
  rw [collect_val]
  have a := r.nodup.filter (fun i => decide (i ∈ C))
  have j (i : V) : i ∈ r.indices.filter (fun i => decide (i ∈ C)) ↔ i ∈ C := by
    simp [r.contains]
  refine ⟨a,j,?_⟩
  rw [← List.toFinset_card_of_nodup a]
  congr 1; ext; simp only [List.mem_toFinset,j]

end
end FastLDMI.Tier.Tiny
