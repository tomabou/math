import NR15.Tier.OARows
/-! Attaching a tail changes only labels. The support and
independence of the local response rows are preserved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Flag.Ordered.TF (emitted)

theorem same_rows (A : Sequence I F) (Y : Finset I) :
    Set.range (emitted (A.map (close Y))) = Set.range (emitted A) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨w,m,q⟩ := List.mem_map.mp (List.get_mem _ j)
    obtain ⟨i,t⟩ := List.mem_iff_get.mp m
    have h := congrArg Prod.fst q
    exact ⟨i,(congrArg Prod.fst t).trans h⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,t⟩ := List.mem_iff_get.mp (List.mem_map.mpr
    ⟨_,List.get_mem A i,rfl⟩ : close Y (A.get i) ∈ A.map (close Y))
  have h := congrArg Prod.fst t
  exact ⟨j,h⟩

theorem free_close (a : LinearIndependent F (emitted A)) :
    LinearIndependent F (emitted (A.map (close Y))) := by
  induction A with
  | nil => exact a
  | cons v A ih =>
    rw [List.map_cons,cons,same_rows]
    obtain ⟨b,m⟩ := cons.mp a
    exact ⟨ih b,m⟩

theorem Rows.close_rows (a : Rows S A) (q : Option (Finset I)) :
    Rows S (complete A q) := by
  cases q with
  | none => exact Rows.nil _ _ _
  | some Y =>
    refine ⟨?_,free_close a.indep⟩
    intro v m
    obtain ⟨w,t,rfl⟩ := List.mem_map.mp m
    exact a.space w t

theorem Rows.one (m : i ∈ S) (d : Option (I × Finset I)) : Rows S (secondRow F i d) := by
  rcases d with _|⟨j,Y⟩
  · exact Rows.nil _ _ _
  rw [secondRow]
  refine ⟨?_,cons.mpr ⟨(Rows.nil F I S).indep,?_⟩⟩
  · intro v t
    rw [List.mem_singleton.mp t]
    exact on_axis m
  have e : Set.range (emitted ([] : Sequence I F)) = ∅ := by
    ext x
    simp
  rw [e,Submodule.span_empty,Submodule.mem_bot]
  exact fun q => (one_ne_zero : (1:F) ≠ 0) (by simpa [axis] using congrFun q i)

theorem rebase (a : Highest h ρ ι (Realizes K h S f) A)
    (o : StarOrder h κ) (m : Aligned S ι κ) :
    Highest h ρ κ (Realizes K h S f) A := by
  refine ⟨o,a.ordered,?_⟩
  intro P v D e g u b Y q y
  have z := a.ordered.found _ _ _ e _ u b
  exact a.forward _ _ _ e _ u b Y (m.higher z.hit.1.1 y.hit.1.1 q) y

end NR15.Tier.OA
