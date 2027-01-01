import FastLDMI.Global.Finder.Marks

/-! # Locating an old witness mark for each erased small branch -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Small Tower

def Witness (D E C : Finset V) (x y : Store V K) (i : V) :=
  ((∀ j ∈ C, j ∉ D) ∧ Loss 0 (quiet E (path C x i)) (path C y i)) ∨
  ∃ j ∈ C, j ∈ D ∧ Loss (joint x i j - joint y i j) (quiet E (path C x i)) (path C y i)

theorem across {s t : Store V K} {J : Finset V}
    (w : Witness D E J s t i) (k : Keep J C s x) (k' : Keep J C t y)
    (sub : J ⊆ C) (inside : i ∈ J) (m : ∃ j ∈ C, j ∈ D) :
    ∃ j ∈ C, j ∈ D ∧ Loss (joint x i j - joint y i j) (quiet E (path C x i)) (path C y i) := by
  rw [← kept k inside,← kept k' inside]
  rcases w with ⟨d,v⟩|⟨j,g,b,v⟩
  · obtain ⟨j,g,b⟩ := m
    have e : j ∉ J := fun a => d _ a b
    refine ⟨j,g,b,?_⟩
    rw [Balance.outside k inside g e,Balance.outside k' inside g e,sub_zero]
    exact v
  refine ⟨j,sub g,b,?_⟩
  rw [← Balance.equal_at k inside g,← Balance.equal_at k' inside g]
  exact v

theorem raised (b : Branch P (inside C) h q L l f x.toBed M)
    (hit : ∃ j ∈ C, j ∈ D) (u : D ⊆ E)
    (kids : ∃ j ∈ C, j ∈ D ∧ Loss (joint x i j - joint y i j)
      (quiet E (path C x i)) (path C y i))
    (walk : Tide C y z l) (p : i ∈ C) :
    Witness D E C (Rise.crown h q l f x) z i := by
  obtain ⟨j,r,d,w⟩ := kids
  have e := w.trans (walk.joint_loss p r)
  have m : (C ∩ E).Nonempty := ⟨j,mem_inter.mpr ⟨r,u d⟩⟩
  refine .inr ⟨j,r,d,?_⟩
  rw [at_fork m,Rise.crown_joint b]
  exact e.mono (by omega)

end Path

end
end FastLDMI.Global.Finder
