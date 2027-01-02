import NR15.Root.CopyTests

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


open DNS.Spine DNS
variable {X Y Z : Finset I}

theorem Front.ready (s : Stars K h) (a : Front K h ρ Q U Rₚ Uₚ L)
    (w : Blind L f g (slice S c)) (v : End S c p) :
    Ready K h S (ren (frame p) (Realizes K h S c)) Rₚ f g :=
  fun _ _ m => effective_first s v fun _ i _ j =>
    miss_nil.mpr ((a.lane.missing a.test).mp (w _ i _ j) _ _ m)

theorem Bridge.ready (s : Stars K h) (a : Front K h ρ Q U Rₚ Uₚ L)
    (r : Cross K X Y c d) (b : AllOrNone h X) (k : AllOrNone h Y)
    (u : X ⊆ U) (v : Y ⊆ U) (z : Denied K h f g Y)
    (t : OpenAt L f (Space K h Y d))
    (a' : Front K h ρ T Z Dₚ Vₚ (L++M)) (e : End S q p)
    (i : ∀ u ∈ M, u.1 ∈ Space K h X c) (j : slice S q ⊆ Space K h X c) :
    Ready K h S (ren (frame p) (Realizes K h S q)) Dₚ f g :=
  a'.ready s (((bridge s a r b k u v z t).extend i).weaken j) e

theorem Space.on (s : Stars K h) (a : x ∈ Space K h S c) : On S x := by
  intro i m
  rw [← axis_dot x]
  exact a _ fun X l u => by
    obtain ⟨y,w,t⟩ := u.ray (flat_choice s l.2.1 l.2.2)
    rw [axis_dot] at t
    exact t (w.rad.1 _ (fun g => m (l.1 g)))

theorem Space.orth (s : Stars K h) (a : x ∈ Space K h S c) : c ⬝ᵥ x = 0 :=
  a _ fun X l u => by
    obtain ⟨y,w,t⟩ := u.ray (flat_choice s l.2.1 l.2.2)
    exact t w.orth

def Sealed (K : Matrix I I F) (S U : Finset I) :=
  ∀ i ∈ U, ∀ j ∈ S, K i j = 0

theorem Sealed.dot (a : Sealed K S U) (i : I) (t : i ∈ U) (m : On S x) :
    K i ⬝ᵥ x = 0 := by
  rw [dotProduct_comm,dot_on (b:=0) m (a i t),dotProduct_zero]

def Mouth (K : Matrix I I F) (h : I → I) (S : Finset I) (c : I → F) :=
  ∃ T ⊆ S, ∃ W ⊆ Space K h S c, Barrier K h T W ∧ Later K W (S \ T)

theorem Mouth.openAt (s : Stars K h) (a : Front K h ρ Q U Rₚ Uₚ L)
    (n : Saturated K h f) (r : Cross K X Y c d) (v : Y ⊆ U)
    (j : Y ≠ univ) (m : Mouth K h Y d) (z : Sealed K Y (U \ (X ∪ Y))) :
    OpenAt L f (Space K h Y d) := by
  obtain ⟨T,t,W,w,b,k⟩ := m
  have p : Later K W (U \ T) := by
    intro x q i h
    by_cases g : i ∈ Y
    · exact k _ q _ (mem_sdiff.mpr ⟨g,(mem_sdiff.mp h).2⟩)
    have y := Space.on s (w q)
    by_cases e : i ∈ X
    · change (K *ᵥ x) i = 0
      rw [r.rl e y,Space.orth s (w q),mul_zero,neg_zero]
    exact z.dot i (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,by simp [e,g]⟩) y
  obtain ⟨x,q,h⟩ := (a.seen _ n).wake s n b (t.trans v)
    (fun e => j (Subset.antisymm (subset_univ _) (e ▸ t))) p
  exact ⟨x,w q,h⟩

end NR15.Root.Flag
