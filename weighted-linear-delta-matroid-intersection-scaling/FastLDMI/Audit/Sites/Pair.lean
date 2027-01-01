import FastLDMI.Audit.Sites.Fresh

/-!
The original `TF.Tiny` uses `Finset.toList` for two rows. This is an
unordered pair. Whenever the pivot belongs to the site, reading the
two stored list entries in either order selects exactly the same other
coordinate, and constructs the same engine with the same operation count.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF

inductive ReadTwo (A : Label V K) : Engine V K → ℕ → Prop
  | read {i j : V} : A.rows = [i,j] →
      ReadTwo A (leaf A.site (if i = A.pivot then j else i))
        (steps [.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write,.write])

variable {A : Label V K} {i j x y : V} {E : Engine V K}

omit [Field K] in
theorem other_eq (p : Ready d A.rows) (m : A.pivot ∈ A.rows)
    (a : A.rows = [i,j]) (b : A.site.zone.toList = [x,y]) :
    (if i = A.pivot then j else i) = (if x = A.pivot then y else x) := by
  have e : A.site.zone.toList.Perm A.rows := List.toFinset_toList p.nodup
  rw [a,b] at e
  have u := e.mem_iff (a:=x)
  have v := e.mem_iff (a:=y)
  have w := e.nodup_iff.mpr (a ▸ p.nodup)
  rw [a] at m
  simp only [List.mem_cons,List.not_mem_nil,not_false_eq_true,List.nodup_cons] at u v w m
  grind

theorem readTwo_iff (p : Ready d A.rows) (m : A.pivot ∈ A.rows) :
    ReadTwo A E n ↔ Tiny A.site E n := by
  have len : A.site.zone.toList.length = A.rows.length :=
    (List.toFinset_toList p.nodup).length_eq
  constructor
  · intro z
    cases z with
    | read a =>
      obtain ⟨x,y,b⟩ := List.length_eq_two.mp (len.trans (by rw [a];rfl))
      rw [other_eq p m a b]
      exact .read b
  intro z
  cases z with
  | read b =>
    obtain ⟨i,j,a⟩ := List.length_eq_two.mp (len.symm.trans (by rw [b];rfl))
    have t := ReadTwo.read a
    rw [other_eq p m a b] at t
    exact t

end FastLDMI.Audit.Sites
