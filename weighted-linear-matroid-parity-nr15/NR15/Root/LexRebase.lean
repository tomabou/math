import NR15.Root.LexOffers

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ ι κ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {L M D : List (Gate I F)}
  {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
  {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}
  {W : Set (I → F)} {V : Stages I F} {l : Section I F}
open DNS.Spine DNS

def Aligned (S : Finset I) (ι κ : I → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ι i < ι j ↔ κ i < κ j

theorem initialOrder (h : I → I) : ∃ ι, StarOrder h ι := by
  let e := Fintype.equivFin I
  refine ⟨fun i => (e (h i)).val,fun i j => ?_⟩
  exact ⟨fun u => e.injective (Fin.ext u),fun u => congrArg (fun x => (e x).val) u⟩

theorem mergeOrder (a : StarOrder h ι) (b : StarOrder h κ) (l : AllOrNone h S)
    (d : Disjoint S T) : ∃ m, StarOrder h m ∧ Before m S T ∧ Aligned S ι m ∧ Aligned T κ m := by
  let n := univ.sup ι
  let m := fun i => if i ∈ S then ι i else n+1+κ i
  have s (i) (v : i ∈ S) : m i = ι i := if_pos v
  have t (i) (v : i ∈ T) : m i = n+1+κ i :=
    if_neg (fun u => disjoint_left.mp d u v)
  have p (i) : ι i ≤ n := Finset.le_sup (f:=ι) (mem_univ i)
  refine ⟨m,?_,fun i y j z => ?_,fun i y j z => by rw [s _ y,s _ z],fun i y j z => ?_⟩
  · intro i j
    by_cases v : i ∈ S
    · rw [s _ v]
      by_cases w : j ∈ S
      · rw [s _ w,a]
      rw [show m j = _ from if_neg w]
      exact iff_of_false (by have := p i; omega) (fun u => w (l _ v _ u.symm))
    rw [show m i = _ from if_neg v]
    by_cases w : j ∈ S
    · rw [s _ w]
      exact iff_of_false (by have := p j; omega) (fun u => v (l _ w _ u))
    rw [show m j = _ from if_neg w,add_right_inj,b]
  · rw [s _ y,t _ z]
    have := p i
    omega
  rw [t _ y,t _ z,add_lt_add_iff_left]

theorem Aligned.mono (e : Aligned S ι κ) (u : T ⊆ S) : Aligned T ι κ :=
  fun i y j z => e _ (u y) _ (u z)

theorem Aligned.higher {A B : Finset I} (e : Aligned S ι κ) (a : A ⊆ S) (b : B ⊆ S)
    (q : Higher h ρ κ A B) : Higher h ρ ι A B := by
  intro i m
  rcases q i m with z|⟨j,n,t|t⟩
  · exact .inl z
  · exact .inr ⟨j,n,.inl t⟩
  exact .inr ⟨j,n,.inr ⟨t.1,(e _ (a m) _ (b n)).mpr t.2⟩⟩

theorem Endure.move {α : Type} {R : Real I α} {A : Cards I α} {P : Tests α}
    (a : Endure h ρ ι R P A) (b : Client h ρ R P A)
    (p : ∀ X x, R X x → X ⊆ S) (u : Aligned S ι κ) :
    Endure h ρ κ R P A := by
  rintro m d H v q n e g X y ⟨x,z,t⟩
  obtain ⟨_,z',_⟩ := b.found _ d _ _ q
  exact a _ d _ _ q _ e g X (u.higher (p _ _ z') (p _ _ z) y) ⟨x,z,t⟩

theorem Rule.move (a : Rule K h ρ ι R A) (b : Offers K h ρ T R A) (u : Aligned T ι κ) :
    Rule K h ρ κ R A := by
  refine ⟨a.term.move b.term.toClient (fun _ _ y => (b.legal _ _ y).1) u,
    a.via.move b.via.toClient ?_ u⟩
  rintro _ _ ⟨_,z,_⟩
  exact (b.legal _ _ z).1

end NR15.Root.Flag
