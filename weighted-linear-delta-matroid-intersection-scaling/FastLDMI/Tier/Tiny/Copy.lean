import FastLDMI.Tier.Tiny.Products

/-! # Updating a subtree and its internal contacts by a list of its indices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Pulse Trial

def copy (l : List V) (x y : Store V K) : Pulse (Store V K) := do
  let a ← ref x.m
  let b ← ref y.m
  let c ← edit l a fun i _ => Pulse.read b i
  let d ← ref x.q
  let e ← ref y.q
  let f ← edit l d fun i _ => Pulse.read e i
  let g ← ref x.nodes
  let h ← ref y.nodes
  let u ← edit l g fun i _ => Pulse.read h i
  let v ← ref x.B
  let w ← ref y.B
  let k ← edit l v fun i row => edit l row fun j _ => Pulse.cell w i j
  let s ← ref (Bed.mk c f (Matrix.of k))
  ref (Store.mk s u)

variable {l : List V}

theorem copy_time (l : List V) (x y : Store V K) :
    (copy l x y).time ≤ 40+l.length*76+l.length*(l.length*23) := by
  have c := edit_le (p:=fun i (_ : V) => Pulse.read y.m i) (n:=3)
    (fun _ _ => le_rfl) l x.m
  have f := edit_le (p:=fun i (_ : ℤ) => Pulse.read y.q i) (n:=3)
    (fun _ _ => le_rfl) l x.q
  have u := edit_le (p:=fun i (_ : Twig V K) => Pulse.read y.nodes i) (n:=3)
    (fun _ _ => le_rfl) l x.nodes
  have k := edit_le (p:=fun i row => edit l row fun j _ => Pulse.cell y.B i j)
    (n:=3+l.length*23) (fun _ _ => edit_le (n:=7) (fun _ _ => le_rfl) _ _) l x.B
  simp only [copy,bind_time,bind_val,ref_time,ref_val]
  linarith

theorem copy_here (r : l.Nodup) (t : ∀ i, i ∈ l ↔ c i) (x y : Store V K) :
    Twin c y (copy l x y).val := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i
  · intro h
    simp only [copy,bind_val,ref_val,edit_val r,if_pos ((t _).mpr h)]; rfl
  · intro h
    simp only [copy,bind_val,ref_val,edit_val r,if_pos ((t _).mpr h)]; rfl
  · intro h
    simp only [copy,bind_val,ref_val,edit_val r,if_pos ((t _).mpr h)]; rfl
  intro j a b
  simp only [copy,bind_val,ref_val,Matrix.of_apply,edit_val r,if_pos ((t _).mpr a),
    if_pos ((t _).mpr b),cell_val]

theorem copy_away (r : l.Nodup) (t : ∀ i, i ∈ l ↔ c i)
    (p : Separate d c) (x y : Store V K) :
    Twin d x (copy l x y).val := by
  have off (i : V) (a : d i) : i ∉ l := mt (t i).mp (p _ a)
  refine ⟨?_,?_,?_,?_⟩ <;> intro i
  · intro a; simp only [copy,bind_val,ref_val,edit_val r,if_neg (off _ a)]
  · intro a; simp only [copy,bind_val,ref_val,edit_val r,if_neg (off _ a)]
  · intro a; simp only [copy,bind_val,ref_val,edit_val r,if_neg (off _ a)]
  intro j a _
  simp only [copy,bind_val,ref_val,Matrix.of_apply,edit_val r,if_neg (off _ a)]

theorem copy_internal {g : V → V} (r : l.Nodup) (t : ∀ i, i ∈ l ↔ partOf g h i)
    (s : Aligned g x.B) (y : Store V K) : Aligned g (copy l x y).val.B := by
  intro i j n
  by_cases p : i ∈ l
  · by_cases b : j ∈ l
    · exact (belongs.mp ((t _).mp p)).trans (belongs.mp ((t _).mp b)).symm
    apply s
    simpa only [copy,bind_val,ref_val,Matrix.of_apply,edit_val r,if_pos p,if_neg b] using n
  apply s
  simpa only [copy,bind_val,ref_val,Matrix.of_apply,edit_val r,if_neg p] using n

end
end FastLDMI.Tier.Tiny
