import NR15.Root.Duplicates

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


theorem concat_probe (L M : PathList I F) (f g x y : I → F) :
    probe (L++M) f g x y = probe L f g (fold M (x,y)).1 (fold M (x,y)).2 := by
  rw [probe,visit_append,probe,fold_eq]
  rfl

theorem Signals.zip (a : Signals L Uₚ) (b : Signals M Vₚ) :
    Signals (L++M) (zip (·++·) Uₚ Vₚ) := by
  intro f g x y
  rw [miss_append]
  constructor
  · intro u v m
    obtain ⟨w,t,z⟩ := List.mem_flatMap.mp m
    obtain ⟨i,q,rfl⟩ := List.mem_map.mp z
    change probe (i.1++w.1) f g x y = 0
    rw [concat_probe]
    refine (a _ _ _ _).mp ?_ _ q
    intro D n
    rw [← concat_probe,probe,visit_append]
    exact (b _ _ _ _).mp (u D n) _ t
  intro u D n
  apply (b _ _ _ _).mpr
  intro w t
  have a₁ : Miss L f g (fold w.1 (x,y)).1 (fold w.1 (x,y)).2 := by
    apply (a _ _ _ _).mpr
    intro i q
    rw [← concat_probe]
    exact u _ (List.mem_flatMap.mpr ⟨w,t,List.mem_map.mpr ⟨i,q,rfl⟩⟩)
  have j := a₁ D n
  rw [← concat_probe,probe,visit_append] at j
  exact j

theorem Signals.start (I F : Type) [Field F] [Fintype I] [DecidableEq I] [DecidableEq F] :
    Signals [] [skip I F] :=
  fun _ _ _ _ => by simp [miss_nil,skip,probe,visit]

theorem Lane.missing (a : Lane K h ρ S T Rₚ Uₚ) (b : Signals L Uₚ) :
    Miss L f g x y ↔ ∀ Q M, Rₚ Q M → probe M f g x y = 0 :=
  (b _ _ _ _).trans a.failure.symm

theorem Lane.reduced (a : Lane K h ρ S T Rₚ Uₚ) (b : Signals L Uₚ)
    (z : End Q c p) {W : Set (I → F)}
    (k : ∀ x ∈ W, Miss L f g x y) (r : Seen L f y)
    (e : slice Q c ⊆ W) (n : U ⊆ Q) (l : Flat K U)
    {X : Finset I} (m : Rₚ X D) :
    Hit K U (visit D f g).1 (visit D f g).2 ↔
    ∃ x, Ray K U c x ∧ probe D f g x p ≠ 0 := by
  have d := blind r k
  exact z.test (fun _ i _ j => miss_nil.mpr
    ((a.missing b).mp (d _ (e i) _ (e j)) _ _ m)) n l

end NR15.Root.Flag
