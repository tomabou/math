import NR15.Root.BlockOrders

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


theorem choice_union (l : DNS.AllOrNone h S) (r : DNS.AllOrNone h T)
    (u : Q ⊆ S) (v : U ⊆ T) (b : Disjoint S T)
    (x : Path.Choice h id Q) (y : Path.Choice h id U) : Path.Choice h id (Q ∪ U) := by
  intro i m
  rcases mem_union.mp m with m|m
  · obtain ⟨j,a,d,t⟩ := x _ m
    refine ⟨j,a,d,fun k e => ?_⟩
    have n : k ∉ U := fun s => disjoint_left.mp b (l i (u m) _ e) (v s)
    rw [mem_union,or_iff_left n,t _ e]
  obtain ⟨j,a,d,t⟩ := y _ m
  refine ⟨j,a,d,fun k e => ?_⟩
  have n : k ∉ Q := fun s => disjoint_left.mp b (u s) (r i (v m) _ e)
  rw [mem_union,or_iff_right n,t _ e]

theorem choice_inside (u : DNS.AllOrNone h S) (b : Disjoint S T)
    (p : Q ⊆ S) (q : U ⊆ T) (m : Path.Choice h id (Q ∪ U)) : Path.Choice h id Q := by
  have e : (Q ∪ U) ∩ S = Q := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun n => n.1.resolve_right fun y => disjoint_left.mp b n.2 (q y),
      fun n => ⟨.inl n,p n⟩⟩
  exact e ▸ restrict_choice u m

theorem full_union (a : DNS.AllOrNone h S) (b : DNS.AllOrNone h T) :
    DNS.AllOrNone h (S ∪ T) := by
  intro i m j q
  rcases mem_union.mp m with p|p
  · exact mem_union_left _ (a _ p _ q)
  exact mem_union_right _ (b _ p _ q)

def Through (K : Matrix I I F) (h : I → I) (S T : Finset I)
    (R : Real I (PathList I F)) :=
  ∀ X, X ⊆ S → Path.Choice h id X → ∀ Y, Live h T Y → ∀ f g,
    Hit K (X ∪ Y) f g ↔ ∃ L, R X L ∧ Hit K Y (visit L f g).1 (visit L f g).2

structure Lane (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S T : Finset I)
    (R : Real I (PathList I F)) (A : Cards I (PathList I F)) : Prop where
  area : DNS.AllOrNone h S
  legal : ∀ X L, R X L → X ⊆ S ∧ Path.Choice h id X
  order : Client h ρ R TestPath A
  act : Through K h S T R

theorem begin (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (T : Finset I) :
    Lane K h ρ ∅ T (singleton (skip I F)) [skip I F] := by
  refine ⟨by simp [DNS.AllOrNone],?_,start _ _,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    simp [Path.Choice,skip]
  intro X m _ Y _ f g
  rw [subset_empty.mp m,empty_union]
  exact ⟨fun y => ⟨[],⟨rfl,rfl⟩,y⟩,by rintro ⟨_,⟨_,rfl⟩,y⟩; exact y⟩

theorem inter_eq {X Y : Finset I} (m : X ⊆ S) (n : Y ⊆ T)
    (d : Disjoint S T) : (X ∪ Y) ∩ S = X := by
  ext i
  rw [mem_inter,mem_union]
  exact ⟨fun t => t.1.resolve_right fun y => disjoint_left.mp d t.2 (n y),
    fun p => ⟨.inl p,m p⟩⟩

theorem valid_union (a : DNS.AllOrNone h S) (b : DNS.AllOrNone h T)
    (d : Disjoint S T) (s : Q ⊆ S) (q : Path.Choice h id Q) (l : Live h T U) :
    Live h (S ∪ T) (Q ∪ U) :=
  ⟨union_subset_union s l.1,choice_union a b s l.1 d q l.2.1,
    l.2.2.mono subset_union_right⟩

end NR15.Root.Flag
