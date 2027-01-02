import NR15.Root.Backwards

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


def skip (I F : Type) : Item I (PathList I F) := ([],∅)
def options (K : Matrix I I F) (A : Cards I (Gate I F)) :=
  A.map (rename (transit K)) ++ [skip I F]
def passes (K : Matrix I I F) (R : Real I (Gate I F)) :=
  plus (ren (transit K) R) (singleton (skip I F))

structure Offers (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S : Finset I)
    (R : Real I (Gate I F)) (A : Cards I (Gate I F)) : Prop where
  legal : ∀ Q v, R Q v → Live h S Q
  term : Dealer h ρ R TestRows A
  via : Dealer h ρ (ren (transit K) R) TestPath (A.map (rename (transit K)))

theorem Offers.pass (t : Offers K h ρ S R A) :
    Dealer h ρ (passes K R) TestPath (options K A) := by
  apply t.via.append (single ..)
  rintro S T x y ⟨z,b,rfl⟩ ⟨rfl,_⟩ u
  obtain ⟨i,m⟩ := (t.legal _ _ b).2.2
  have := u i m
  simp [skip] at this

theorem Offers.live (t : Offers K h ρ S R A) (m : passes K R Q L) :
    Q ⊆ S ∧ Path.Choice h id Q := by
  rcases m with ⟨v,q,_⟩|⟨rfl,_⟩
  · exact ⟨(t.legal _ _ q).1,(t.legal _ _ q).2.1⟩
  exact ⟨empty_subset _,by simp [Path.Choice,skip]⟩

theorem Offers.point {E : Sequence I F}
    (g : Ordered h ρ (Realizes K h S f) E) (p : I → F) :
    Offers K h ρ S (ren (frame p) (Realizes K h S f)) (E.map (rename (frame p))) := by
  refine ⟨?_,g.real.rename _ (fun _ t => frame_test t p),?_⟩
  · rintro _ _ ⟨_,r,_⟩
    exact r.1
  have e : ren (transit K) (ren (frame p) (Realizes K h S f)) =
      ren (transit K ∘ frame p) (Realizes K h S f) := by
    ext Q y
    constructor
    · rintro ⟨_,⟨x,r,rfl⟩,rfl⟩
      exact ⟨x,r,rfl⟩
    rintro ⟨x,r,rfl⟩
    exact ⟨_,⟨_,r,rfl⟩,rfl⟩
  rw [e,List.map_map]
  exact g.real.rename _ (fun _ t => track_test t K p)

theorem Offers.exact (z : ∀ v ∈ A, Live h S v.2)
    (a : A.Pairwise (fun u v => ¬Weak h ρ u.2 v.2)) :
    Offers K h ρ S (all A) A :=
  ⟨fun Q v m => z (v,Q) m,sorted _ _ _ a,(sorted h ρ (fun _ => True) a).rename _
    (fun _ _ => trivial)⟩

theorem start (h : I → I) (ρ : I → ℕ) :
    Client h ρ (singleton (skip I F)) TestPath [skip I F] :=
  (single _ _ _ _).toClient

theorem attach (t : Client h ρ Rₚ TestPath Uₚ) (u : Offers K h ρ T R A)
    (d : ∀ X a, Rₚ X a → X ⊆ S) (l : DNS.AllOrNone h S) (r : DNS.AllOrNone h T)
    (b : Disjoint S T) :
    Client h ρ (pairs (·++·) Rₚ (passes K R)) TestPath (zip (·++·) Uₚ (options K A)) :=
  (blend_path I F).client t u.pass (split_of l r b d (fun _ _ p => (u.live p).1))

theorem finalize (t : Client h ρ Rₚ TestPath Uₚ) (u : Offers K h ρ T R A)
    (d : ∀ X a, Rₚ X a → X ⊆ S) (l : DNS.AllOrNone h S) (r : DNS.AllOrNone h T)
    (b : Disjoint S T) :
    Client h ρ (pairs fold Rₚ R) TestRows (zip fold Uₚ A) :=
  (blend_tail I F).client t u.term (split_of l r b d (fun _ _ p => (u.legal _ _ p).1))

end NR15.Root.Flag
