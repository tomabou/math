import FastLDMI.Tier.Stream.Charge

/-! # The emitted contact stream realizes the padded local skew matrix -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}


open Material

def contact (e : V ≃ Fin m) (s : Entry V K) : Sq K m :=
  Matrix.of fun i j => if e.symm i ∈ s.item.scope ∧ e.symm j ∈ s.item.scope then
    s.item.low.B (e.symm i) (e.symm j) else 0

def patch (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) (i j : V) :=
  Pending.cell n (contact e s) (e i) (e j)

def block (r : Axis V) (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :=
  r.indices.flatMap fun i => (row r s i).map (patch n e s i)

def drops (r : Axis V) (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :=
  (block r n e s).map Instruction.add

section
omit [Fintype V]

theorem contact_alt (a : Good s) (e : V ≃ Fin m) : Alt (contact e s) := by
  constructor
  · intro i
    by_cases h : e.symm i ∈ s.item.scope <;> simp [contact,h,a.diag]
  intro i j
  by_cases h : e.symm i ∈ s.item.scope
  · by_cases b : e.symm j ∈ s.item.scope
    · simp [contact,h,b,a.skew _ h _ b]
    simp [contact,b]
  simp [contact,h]

theorem contact_support (r : Axis V) (e : V ≃ Fin m) (a : Good s)
    (i j : V) (v : j ∉ row r s i) : contact e s (e i) (e j) = 0 := by
  simp only [contact,of_apply,Equiv.symm_apply_apply]
  split
  next p =>
    by_contra n
    exact v ((a.mem_row ..).mpr ⟨p.1,p.2,a.border _ p.1 _ p.2 n⟩)
  rfl

theorem drops_spec (r : Axis V) (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :
    Legal (drops r n e s) 0 ∧ Material.width (drops r n e s) = 0 ∧
      breadth (drops r n e s) = 0 := Pending.add_shape _

end

theorem drops_length (r : Axis V) (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :
    (drops r n e s).length = pairs r s := by
  have k : r.indices.toFinset = univ := by ext; simp [r.contains]
  rw [drops,block,List.length_map,length_flat,pairs,← k,List.sum_toFinset _ r.nodup]
  simp

theorem row_sum (r : Axis V) (a : Good s) (e : V ≃ Fin m) (x y : Fin (m+n)) (i : V) :
    (((row r s i).map (patch n e s i)).map fun w => Material.amount w x y).sum =
      ∑ j, Material.amount (Pending.cell n (contact e s) (e i) j) x y := by
  let f := fun j => Material.amount (patch n e s i j) x y
  have u : ∑ j : V, f j = ∑ j, Material.amount (Pending.cell n (contact e s) (e i) j) x y :=
    e.sum_comp fun j => Material.amount (Pending.cell n (contact e s) (e i) j) x y
  rw [← u,List.map_map]
  change ((row r s i).map f).sum = _
  rw [← List.sum_toFinset _ (row_nodup ..)]
  refine sum_subset (subset_univ _) ?_
  intro j _ g
  have z := contact_support r e a i j (by simpa using g)
  simp [patch,Pending.cell,Material.amount,z]

theorem sum_block (r : Axis V) (a : Good s) (e : V ≃ Fin m) (x y : Fin (m+n)) :
    ((block r n e s).map fun w => Material.amount w x y).sum =
      ∑ i, ∑ j, Material.amount (Pending.cell n (contact e s) i j) x y := by
  let f := fun i => ∑ j, Material.amount (Pending.cell n (contact e s) i j) x y
  have g (l : List V) : ((l.flatMap fun i => (row r s i).map (patch n e s i)).map
      fun w => Material.amount w x y).sum = (l.map fun i => f (e i)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,row_sum r a,ih,
        List.map_cons,List.sum_cons]
  have k : r.indices.toFinset = univ := by ext; simp [r.contains]
  rw [block,g,← List.sum_toFinset _ r.nodup,k]
  exact e.sum_comp f

theorem drop_exact (r : Axis V) (a : Good s) (e : V ≃ Fin m) (G : Sq K (m+n)) :
    Pending.decode (applyList G (drops r n e s)) =
      Pending.decode G + Frontier.pad (Fin n) (-(contact e s)) := by
  have c : Chosen (fun _ => true) (id : Fin m → Fin m) := by
    exact ⟨Function.injective_id,fun _ => by simp [MM.Schur.mem_mask]⟩
  have d : Pending.Local (fun _ => true) (contact e s) := by
    intro i p; simp [MM.Schur.mem_mask] at p
  ext i j
  simp only [Pending.decode,submatrix_apply,drops,Pending.add_exact,sum_block r a,add_apply]
  exact congrArg (_ + ·) (Pending.sum_contact c d (contact_alt a e) i j)

end
end FastLDMI.Tier.Stream
