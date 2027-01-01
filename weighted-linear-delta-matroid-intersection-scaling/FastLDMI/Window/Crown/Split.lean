import FastLDMI.Window.Crown.Potentials

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

structure Branch (D C : Finset V) (m g : V → V) : Prop where
  inside : C ⊆ D
  common : ∀ i ∈ C, ∀ j ∈ D, m j = m i ↔ j ∈ C
  refined : ∀ i ∈ C, ∀ j ∈ D, g j = g i → j ∈ C
  outside : ∀ i ∈ D, i ∉ C → g i = m i
  prior : ∀ i ∈ C, m i ∈ C
  next : ∀ i ∈ C, g i ∈ C
  fixed : ∀ i ∈ C, g (g i) = g i
  split : ∃ i ∈ C, ∃ j ∈ C, g i ≠ g j

namespace Branch
variable (a : Branch D C m g)
include a

theorem coarse (x : i ∈ C) : part D m i = C := by
  ext j; rw [mem]
  exact ⟨fun h => (a.common _ x _ h.1).mp h.2,fun p => ⟨a.inside p,(a.common _ x _ (a.inside p)).mpr p⟩⟩

theorem fine (x : i ∈ C) : part D g i = part C g i := by
  ext j; rw [mem,mem]
  exact ⟨fun h => ⟨a.refined _ x _ h.1 h.2,h.2⟩,fun p => ⟨a.inside p.1,p.2⟩⟩

theorem away (x : i ∈ D) (y : i ∉ C) : part D m i = part D g i := by
  ext j; rw [mem,mem]
  refine and_congr_right fun p => ?_
  by_cases w : j ∈ C
  · exact iff_of_false (fun h => y ((a.common _ w _ x).mp h.symm))
      (fun h => y (a.refined _ w _ x h.symm))
  rw [a.outside i x y,a.outside j p w]

theorem sum (φ : V → ℕ → ℕ) {u : ℕ} (w :
    (∑ i ∈ C, φ i (part C g i).card)+u ≤ ∑ i ∈ C, φ i C.card) :
    (∑ i ∈ D, φ i (part D g i).card)+u ≤ ∑ i ∈ D, φ i (part D m i).card := by
  rw [← sum_sdiff a.inside,← sum_sdiff a.inside (f:=fun i => φ i (part D m i).card),
    add_assoc]
  refine Nat.add_le_add ?_ ?_
  · exact le_of_eq (sum_congr rfl fun i p => by
      rw [a.away (mem_sdiff.mp p).1 (mem_sdiff.mp p).2])
  convert w using 1
  · exact congrArg (·+u) (sum_congr rfl fun i p => by rw [a.fine p])
  exact sum_congr rfl fun i p => by rw [a.coarse p]

theorem area (t : Major C g H) :
    Crown.area D g + C.card*(C \ H).card ≤ Crown.area D m :=
  a.sum (fun _ n => n) (by simpa [Crown.area,pow_two] using t.area)

theorem light (t : Major C g H) :
    Crown.light D g + (C \ H).card ≤ Crown.light D m :=
  a.sum (fun _ n => Nat.log 2 n) (by simpa [Crown.light] using t.light)

end Branch

end Crown

end
end FastLDMI.Gliding
