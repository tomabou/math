import NR15.Root.Sink
import NR53.Resolution

/-! Legal choices are stated on physical axes, so a small
principal block can be used without carrying any auxiliary
injectivity proofs through subsequent eliminations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset
variable {F I H U : Type} [Field F] [Fintype I] [DecidableEq I]
  {K : Matrix I I F} {A X : Finset I} {L : I → H} {h : H → I}
  {D : Family F I U} {R : Hubs D H} {T : Finset U}

def Choice (L : I → H) (h : H → I) (X : Finset I) :=
  ∀ i ∈ X, ∃ j, L j = L i ∧ j ≠ h (L i) ∧
    ∀ k, L k = L i → (k ∈ X ↔ k = h (L i) ∨ k = j)

def NeutralFree (K : Matrix I I F) (L : I → H) (h : H → I) :=
  ∀ X, Choice L h X → X.Nonempty → ¬ Schur.Nonsingular K X

theorem one_choice {j : I} {k : H} (hub : L (h k) = k) (own : L j = k)
    (ne : j ≠ h k) : Choice L h {h k,j} := by
  intro i e
  have z : L i = k := by
    simp only [mem_insert,mem_singleton] at e
    rcases e with rfl|rfl <;> assumption
  rw [z]
  exact ⟨j,own,ne,fun i _ => by simp⟩

theorem choices {V : Type} [Fintype V] {X : V → Finset I}
    (valid : ∀ i, Choice L h (X i))
    (unique : ∀ i j, ∀ u ∈ X i, ∀ v ∈ X j, L u = L v → i = j) :
    Choice L h (univ.biUnion X) := by
  intro i e
  obtain ⟨a,_,v⟩ := mem_biUnion.mp e
  obtain ⟨j,b,n,d⟩ := valid _ _ v
  refine ⟨j,b,n,?_⟩
  intro k t
  rw [← d _ t]
  constructor
  · intro u
    obtain ⟨m,_,r⟩ := mem_biUnion.mp u
    exact (unique _ _ k r i v t) ▸ r
  intro u
  exact mem_biUnion.mpr ⟨a,mem_univ _,u⟩

theorem success_injective [Fintype U] {c z : I → F}
    (a : (R.inputRow c).success z T) : Function.Injective (R.port T) := by
  classical
  have r := ((R.inputRow c).displays_pins z T).mpr a
  have u := (range_regular _ _).mp r
  intro i j t
  exact Sum.inl.inj (u.1 (a₁:=.inl i) (a₂:=.inl j) (congrArg NR53.Skew.old t))

theorem owner (j : ↥T) (b : Bool) : R.ofAxis (R.port T (j,b)) = R.tag j.val := by
  cases b
  · rfl
  exact R.own _

theorem choices_of_ports (h : Function.Injective (R.port T)) :
    Choice R.ofAxis R.hub (univ.image (R.port T)) := by
  intro i v
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp v
  rw [owner]
  refine ⟨R.tip j.val,rfl,R.diff _,?_⟩
  intro k e
  constructor
  · intro m
    obtain ⟨⟨u,d⟩,_,rfl⟩ := mem_image.mp m
    rw [owner] at e
    have q : u = j := congrArg Prod.fst (h (a₁:=(u,true)) (a₂:=(j,true)) (congrArg R.hub e))
    subst u
    cases d
    · exact Or.inr rfl
    exact Or.inl rfl
  rintro (rfl|rfl)
  · exact mem_image_of_mem (R.port T) (mem_univ (j,true))
  exact mem_image_of_mem (R.port T) (mem_univ (j,false))

theorem choice_singular [Fintype U] {c z : I → F}
    (m : NeutralFree D.B R.ofAxis R.hub)
    (a : (R.inputRow c).success z T) : ¬Regular (D.B.submatrix (R.port T) (R.port T)) := by
  classical
  intro h
  obtain ⟨u,w⟩ := (range_regular _ _).mp h
  have e : Set.range (R.port T) = (univ.image (R.port T) : Set I) := by ext; simp
  rw [e] at w
  apply m _ (choices_of_ports u) _ w
  obtain ⟨_,x,_,t⟩ := (test_iff (Binary.restricted D.form (R.port T))).mp a
  rw [zero_mul,zero_add,dotProduct] at t
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero t
  exact ⟨_,mem_image_of_mem _ hj⟩

end NR15.Root.Path
