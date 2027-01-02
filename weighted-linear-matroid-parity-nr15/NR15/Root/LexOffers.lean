import NR15.Root.LexSplit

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

section Normal
variable {R : Menu I F} {A P B : Sequence I F} {v : Note I F}

theorem Highest.stable (u : Highest h ρ ι R A) (s : A = P ++ v :: B)
    (p : Lost a P) (n : a ⬝ᵥ v.1 ≠ 0)
    (l : ∀ X y z, R X y → R X z → ∃ t : F, z = t • y)
    (q : Lost b P) (w : Higher h ρ ι v.2 T) (m : Won R b T) :
    T = v.2 ∧ b ⬝ᵥ v.1 ≠ 0 := by
  by_cases z : b ⬝ᵥ v.1 = 0
  · obtain ⟨x,g,d⟩ := m
    have nz (r : F) : (a-r • b) ⬝ᵥ v.1 ≠ 0 := by
      rwa [sub_dotProduct,smul_dotProduct,z,smul_zero,sub_zero]
    have y : T = v.2 := by
      by_cases y : a ⬝ᵥ x = 0
      · exact u.forward _ _ _ s _ (p.sub q 1) (nz 1) _ w
          ⟨x,g,by simpa [y] using d⟩
      exact u.forward _ _ _ s _ p n _ w ⟨x,g,y⟩
    let r := a ⬝ᵥ x / (b ⬝ᵥ x)
    obtain ⟨z',u',d'⟩ := u.ordered.found _ _ _ s _ (p.sub q r) (nz r)
    obtain ⟨r',rfl⟩ := l _ _ _ (y ▸ g) u'
    exact (d' (by unfold r; rw [dotProduct_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul (a ⬝ᵥ x / (b ⬝ᵥ x)),
      div_mul_cancel₀ _ d,sub_self,smul_zero])).elim
  exact ⟨u.forward _ _ _ s _ q z _ w m,z⟩


theorem Highest.endure (u : Highest h ρ ι (Realizes K h S f) A) :
    Endure h ρ ι (Realizes K h S f) Score A := by
  rintro p ⟨a,b⟩ H v ⟨⟨D,t⟩,g,n⟩ q ⟨a',b'⟩ c X m y
  exact (and_congr_right fun _ => (b' _).symm).mp
    (u.stable t ((score_iff b).mp g) ((b _).mp n)
      (fun _ _ _ v g => v.2.gen _ g.2.rad g.2.orth)
      ((score_iff b').mp c) m ((won_score b').mp y))

end Normal

structure Rule (K : Matrix I I F) (h : I → I) (ρ ι : I → ℕ)
    (R : Real I (Gate I F)) (A : Cards I (Gate I F)) : Prop where
  term : Endure h ρ ι R TestRows A
  via : Endure h ρ ι (ren (transit K) R) TestPath (A.map (rename (transit K)))

theorem Rule.pass (r : Rule K h ρ ι R A) (t : Offers K h ρ S R A) :
    Endure h ρ ι (passes K R) TestPath (options K A) := by
  apply r.via.append t.via.toClient (Endure.single h ρ ι _ (skip I F))
  rintro S T x y ⟨z,b,rfl⟩ ⟨rfl,_⟩ u
  obtain ⟨i,m⟩ := (t.legal _ _ b).2.2
  have := u i m
  simp [skip] at this

theorem Rule.point {E : Sequence I F}
    (g : Highest h ρ ι (Realizes K h S f) E) (p : I → F) :
    Rule K h ρ ι (ren (frame p) (Realizes K h S f)) (E.map (rename (frame p))) := by
  refine ⟨g.endure.rename _ (fun _ t => frame_test t p),?_⟩
  have e : ren (transit K) (ren (frame p) (Realizes K h S f)) =
      ren (transit K ∘ frame p) (Realizes K h S f) := by
    ext Q y
    constructor
    · rintro ⟨_,⟨x,r,rfl⟩,rfl⟩
      exact ⟨x,r,rfl⟩
    rintro ⟨x,r,rfl⟩
    exact ⟨_,⟨_,r,rfl⟩,rfl⟩
  rw [e,List.map_map]
  exact g.endure.rename _ (fun _ t => track_test t K p)

end NR15.Root.Flag
