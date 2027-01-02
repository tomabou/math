import NR15.Root.HallReach

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] {P V R H E D Q W : Finset ℕ} {A B C : Columns F}
    {a b c d x y : Col F} {i j k : ℕ} {m : ℕ → ℕ}

theorem turns (u : Tilt.Turn R V A B P E m) (t : Triangle R V A) :
    Triangle R V B := by
  intro j z i p a
  by_cases r : j ∈ E
  · obtain ⟨k,_,l,_,_,d⟩ := u.change _ r
    exact (congrFun d _).trans (Pi.single_eq_of_ne (l.trans_le a).ne' _)
  rw [u.same _ r,t _ z _ p a]

theorem Light.turn (g : Light R V A H) (u : Tilt.Turn R V A B P E m) (p : P ⊆ H) :
    E ⊆ H ∧ Light R V B H := by
  have w : E ⊆ H := by
    intro i z
    obtain ⟨k,d,_,_,e,_⟩ := u.change _ z
    obtain ⟨j,h,v⟩ := g.lit _ (mem_inter.mpr ⟨(mem_inter.mp d).2,p (mem_inter.mp d).1⟩)
    exact by_contra fun n => v ((e j (g.sub h)).trans (g.quiet _ (u.transit z) n _ h))
  refine ⟨w,g.sub,g.base,?_,?_⟩
  · intro i z n
    rw [u.same _ (fun y => n (w y))]
    exact g.quiet _ z n
  intro i z
  by_cases r : i ∈ E
  · obtain ⟨k,d,_,_,_,e⟩ := u.change _ r
    exact ⟨k,p (mem_inter.mp d).1,by simp [e]⟩
  rw [u.same _ r]; exact g.lit _ z

theorem turn_top (s : V ⊆ R) (u : Tilt.Turn R V A B P E m) (w : Best R (Pair V A a b) P) :
    Best R (Pair V B a b) P := by
  induction E using Finset.induction_on generalizing B with
  | empty =>
    have e : B = A := funext fun i => u.same i (notMem_empty _)
    rwa [e]
  | @insert i E h ih =>
    obtain ⟨C,j,d,l,p,rfl⟩ := u.split h s
    exact l.best (ih d) p

end NR15.Root.Hall
