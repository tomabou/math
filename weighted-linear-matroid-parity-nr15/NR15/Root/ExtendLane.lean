import NR15.Root.Traffic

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


theorem union_cut (m : Q ⊆ S ∪ T) : Q = (Q ∩ S) ∪ (Q ∩ T) := by
  rw [← inter_union_distrib_left,inter_eq_left.mpr m]

theorem Through.join (a : Through K h S (T ∪ U) Rₚ) (b : Through K h T U Dₚ)
    (e : DNS.AllOrNone h S) (v : DNS.AllOrNone h T) (w : DNS.AllOrNone h U)
    (d : Disjoint S T) (t : Disjoint T U)
    (p : ∀ X L, Rₚ X L → X ⊆ S) (q : ∀ X L, Dₚ X L → X ⊆ T) :
    Through K h (S ∪ T) U (pairs (·++·) Rₚ Dₚ) := by
  intro X m r Y g f h₁
  have l : Live h (T ∪ U) ((X ∩ T) ∪ Y) :=
    valid_union v w t inter_subset_right (restrict_choice v r) g
  have n : X ∪ Y = (X ∩ S) ∪ ((X ∩ T) ∪ Y) := by
    rw [← union_assoc,← union_cut m]
  rw [n,a _ inter_subset_right (restrict_choice e r) _ l]
  constructor
  · rintro ⟨L,y,j⟩
    obtain ⟨M,x,z⟩ := (b _ inter_subset_right (restrict_choice v r) _ g _ _).mp j
    exact ⟨L++M,⟨_,_,_,_,y,x,union_cut m,rfl⟩,by rw [visit_append]; exact z⟩
  rintro ⟨_,⟨V,W,L,M,y,x,rfl,rfl⟩,z⟩
  rw [visit_append] at z
  have c : (V ∪ W) ∩ T = W := by rw [union_comm]; exact inter_eq (q _ _ x) (p _ _ y) d.symm
  rw [inter_eq (p _ _ y) (q _ _ x) d,c]
  exact ⟨L,y,(b W (q _ _ x) (c ▸ restrict_choice v r) _ g _ _).mpr ⟨M,x,z⟩⟩

theorem Lane.add (a : Lane K h ρ S (T ∪ U) Rₚ Uₚ)
    (b : Offers K h ρ T R A) (l : Through K h T U (passes K R))
    (v : DNS.AllOrNone h T) (w : DNS.AllOrNone h U)
    (d : Disjoint S T) (t : Disjoint T U) :
    Lane K h ρ (S ∪ T) U (pairs (·++·) Rₚ (passes K R)) (zip (·++·) Uₚ (options K A)) := by
  have p := fun X L y => (a.legal X L y).1
  have q := fun X L y => (b.live (Q:=X) (L:=L) y).1
  refine ⟨full_union a.area v,?_,attach a.order b p a.area v d,a.act.join l a.area v w d t p q⟩
  rintro _ _ ⟨X,Y,L,M,u,o,rfl,rfl⟩
  exact ⟨union_subset_union (p _ _ u) (q _ _ o),
    choice_union a.area v (p _ _ u) (q _ _ o) d (a.legal _ _ u).2 (b.live o).2⟩

theorem Lane.failure (a : Lane K h ρ S T Rₚ Uₚ) :
    (∀ Q L, Rₚ Q L → probe L f g x y = 0) ↔
    (∀ v ∈ Uₚ, probe v.1 f g x y = 0) := by
  let p := fun L => probe L f g x y ≠ 0
  have h : TestPath p := ⟨_,_,_,_,fun _ => Iff.rfl⟩
  constructor
  · intro u v m
    by_contra n
    obtain ⟨H,v',j⟩ := first_signal (p:=p) (A:=Uₚ) fun l => l _ m n
    obtain ⟨L,t,r⟩ := a.order.found _ h _ _ j
    exact r (u _ _ t)
  intro v Q L m
  by_contra n
  exact a.order.failed _ h (fun i d y => y (v i d)) _ ⟨L,m,n⟩

end NR15.Root.Flag
