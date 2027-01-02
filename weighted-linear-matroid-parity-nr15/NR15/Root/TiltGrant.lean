import NR15.Root.TiltBrand

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


open NR15.Root.Flag
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {D X : Finset I}
    {f p q r : I → F} {L M N : Flag.Sequence I F} {v : Flag.Note I F}
    {W : ℕ → I → F}


namespace Brand
variable (d : Brand R V A a b j W K owner ρ D f L v)
include d

theorem front (r : Realizes K owner D f X p) (e : Weak owner ρ v.2 X)
    (u : j ∈ S → X ≠ v.2)
    (h : Agree R V A B a b j W L E) (w : ∀ i ∈ R, col W p i = B j i) :
    Rights R V A B a b j E S := by
  intro Q t x y n
  obtain ⟨a,z⟩ := d.leading (h.lost t y) e ⟨_,r,(probe_eq w t x).trans_ne n⟩
  exact ⟨(probe_eq d.here t x).symm.trans_ne z,fun l => u l a⟩

theorem back (r : Realizes K owner D f v.2 p)
    (h : Agree R V A B a b j W L E) (w : ∀ i ∈ R, col W p i = B j i)
    (e : ∀ i ∉ E, B i = A i) : Rights R V B A a b j E ∅ := by
  intro Q t x y n
  have o := h.lost t (y.symm fun i m => (e i m).symm)
  exact ⟨(probe_eq w t x).symm.trans_ne
    ((d.test o r).mpr ((probe_eq d.here t x).trans_ne n)),notMem_empty _⟩

theorem residual (g : Open R V A) (w : Best R (Pair V A a b) P)
    (h : j ∈ P) (u : Reach R V A a b P i) (r : Project V A a b P i x)
    (e : Weak owner ρ v.2 X) (t : Live owner D X) (n : X ≠ v.2)
    (l : Flat K X) :
    ¬ Hit K X f (probe W (insert i P) (Function.update (-x) i 1)) := by
  intro z
  obtain ⟨p,b,o⟩ := z.ray l
  have m := quiet_live w g h u r
  exact n (d.leading (d.lead.lost (insert_subset u.row.1 w.sub) m) e ⟨p,⟨t,b⟩,o⟩).1

end Brand

theorem fresh (r : Realizes K owner D f X p) (n : j ∉ S)
    (h : Agree R V A B a b j W L E) (w : ∀ i ∈ R, col W p i = B j i)
    (a₀ : ∀ i ∈ R, col W v.1 i = A j i)
    (o : Normal K owner D f ρ (L ++ [v])) : Rights R V A B a b j E S := by
  intro Q t x y g
  refine ⟨fun m => ?_,n⟩
  have l : Lost (probe W Q x) (L ++ [v]) := by
    intro z l
    rcases List.mem_append.mp l with u|u
    · exact h.lost t y z u
    obtain rfl := List.mem_singleton.mp u
    exact (probe_eq a₀ t x).trans m
  exact Flag.Ordered.skip o _ l _ ⟨_,r,(probe_eq w t x).trans_ne g⟩

end NR15.Root.Tilt
