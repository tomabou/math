import NR15.Contact.Pivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

def count (d : Fin n → Bool) := Fintype.card {i // d i = true}
def span (b : Box F) := (NR53.enumerate (colors b) (total b)).1

theorem count_as (d : Fin n → Bool) :
    count d = ∑ i, if d i then (1:ℕ) else 0 := by
  rw [count,sum_boole,Fintype.card_subtype,Nat.cast_id]

theorem count_max (d : Fin n → Bool) : count d ≤ n := by
  have p := Fintype.card_le_of_injective (Subtype.val : {i // d i = true} → Fin n)
    Subtype.val_injective
  rwa [Fintype.card_fin] at p

theorem extra_bound (p : Flip.Correct x A s X) (π : Aux.Table F) :
    count (colorsAt (x,π) n) ≤ count s + Aux.height π := by
  rw [count_as,Fin.sum_univ_add,count_as]
  simp only [old_color p,new_color p,decide_eq_true_eq]
  apply Nat.add_le_add_left
  rw [sum_boole,Nat.cast_id]
  have d : Function.Injective (fun i : {i : Fin (Aux.width π) // i.val < Aux.height π} =>
      (⟨i.val.val,i.property⟩ : Fin (Aux.height π))) :=
    fun a b e => Subtype.ext (Fin.ext (congrArg (fun i : Fin (Aux.height π) => i.val) e))
  simpa only [Fintype.card_subtype,Fintype.card_fin] using Fintype.card_le_of_injective _ d

theorem enum_size {d : Mem Bool} {a : Ids} {w : ℕ} (v : Lists d w a) (q : w = n)
    (g : ∀ i : Fin n, d i.val = true ↔ s i = true) : a.1 = count s := by
  subst w
  simpa only [count,Fintype.card_fin] using Fintype.card_congr (Flip.ident v g)

theorem span_eq (p : Flip.Correct x A s X) (π : Aux.Table F) :
    span (x,π) = count (colorsAt (x,π) n) :=
  enum_size (enumerate_spec _ _) (by simp [total,p.src.size]) (fun _ => Iff.rfl)

theorem actual_count (p : Flip.Correct x A s X) :
    (Flip.build (amend (x,π))).2.1.1 = (Flip.build x).2.1.1 := by
  let t := fun i : Fin (n+Aux.width π) => decide (i ∈ X.map (Fin.castAdd (Aux.width π)))
  let u := fun i : Fin n => decide (i ∈ X)
  have g : (amend (x,π)).1.1 = n+Aux.width π := by simp [amend,total,p.src.size]
  have f := enum_size (s:=t) (enumerate_spec (amend (x,π)).2 (amend (x,π)).1.1)
    g (fun i => (mask p π i).trans (iff_of_eq decide_eq_true_eq).symm)
  have h := enum_size (s:=u) (Flip.planned p).chosen rfl
    (fun i => (p.mask i).trans (iff_of_eq decide_eq_true_eq).symm)
  have y : Function.Injective (Fin.castAdd (Aux.width π) : Fin n → _) :=
    fun a b e => Fin.ext (congrArg (fun l : Fin (n+Aux.width π) => l.val) e)
  have z (k : Fin (Aux.width π)) : Fin.natAdd n k ∉ X.map (Fin.castAdd (Aux.width π)) := by
    intro l
    obtain ⟨i,_,e⟩ := List.mem_map.mp l
    have a := congrArg Fin.val e
    simp only [Fin.val_castAdd,Fin.val_natAdd] at a
    omega
  apply f.trans
  rw [h,count_as,Fin.sum_univ_add,count_as]
  simp only [t,u,decide_eq_true_eq,z,ite_false,Finset.sum_const_zero,add_zero]
  simp [y.eq_iff]


end NR15.Contact
