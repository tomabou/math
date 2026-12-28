import GMP.Near.Fixed.Map

/-!
# Mapping a checked subroutine over a computed number of cells
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

variable {E F : Type} [Field F] [DecidableEq F]
  {p : E × ℕ → Run ℕ} {n : E → ℕ}

def many (len : Formula F n) (p : E × ℕ → Run ℕ) (x : E) :=
  Cost.bind (len.run x) fun m => map m p x

theorem checkedMany (len : Formula F n) (h : Checked F (fun z => keep z (p z))) :
    Checked F (fun x => keep x (many len p x)) := by
  have pre : Move F (fun z : ℕ × (E × ℕ) × Array ℕ =>
      (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
  have post : Move F (fun z : ℕ × E × Array ℕ => ((z.2.1,z.1),z.2.2)) := by certify_cost
  have step := Checked.output (.input pre (.frame (checkedMapStep h))) post
  have work := checkedLoop (n := fun z : E × ℕ => z.2) (body := fun i x => mapStep p i x.1)
    (.snd .arg) step
  have go := Checked.pipe (.extend .index (.snd .arg) (.lit .index 0)) work
  unfold many map
  exact letKeep len.check (.output go (.split .fst .arg))

theorem many_spec (len : Formula F n) (p : E × ℕ → Run ℕ) :
    ∃ C, ∀ x (P : ℕ → ℕ → Prop) cost,
    (∀ i < n x, P i (p (x,i)).1 ∧ (p (x,i)).2 ≤ cost) →
    let z := many len p x
    z.1.size = n x ∧ (∀ i < n x, P i (load z.1 i)) ∧
      z.2 ≤ C+n x*(cost+7) := by
  obtain ⟨C,b⟩ := len.bounded
  refine ⟨C+4,?_⟩
  intro x P cost price
  have := b x
  obtain ⟨size,items,time⟩ := map_spec P price
  simp only [many,Cost.bind,len.value]
  exact ⟨size,items,by omega⟩

end GMP.Near.Fixed
