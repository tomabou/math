import NR15.Root.LeafPost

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


theorem pair_hit (a : Alt K) (k : K i j = 0) (n : i ≠ j) :
    Hit K {i,j} f g ↔ det f g (axis F i) (axis F j) ≠ 0 := by
  have y := at_pair a k n
  have b : Rad K {i,j} (axis F j) := by
    rw [pair_comm]
    exact (at_pair a (by rw [a.entry,k,neg_zero]) n.symm).rad
  constructor
  · intro t
    exact t.nonzero y.rad b y.ne
      (fun z => (one_ne_zero : (1:F) ≠ 0) (by simpa [axis] using congrFun z j))
      (on_axis (mem_singleton_self _)) (on_axis (mem_singleton_self _))
      (by simpa using n)
  apply hit_of_span
  intro z v
  refine ⟨z i,z j,?_⟩
  ext w
  by_cases u : w = i
  · simp [axis,u,n]
  by_cases p : w = j
  · simp [axis,p,n.symm]
  simp [axis,u,p,v.1 w (by simp [u,p])]

def Effective (K : Matrix I I F) (h : I → I) (S : Finset I) (R : Real I (Gate I F))
    (f g : I → F) :=
  ∀ X, (Live h S X ∧ Hit K X f g) ↔ ∃ v, R X v ∧ det f g v.1 v.2 ≠ 0

theorem Arms.last {u : List I} (l : Arms h ρ S i u) (m : DNS.Spine.Stars K h) :
    Effective K h S (Flag.all (u.map (rowArm F i))) f g := by
  have t (j) (a : j ∈ u) :
      Hit K {i,j} f g ↔ det f g (axis F i) (axis F j) ≠ 0 :=
    pair_hit m.form (m.inside _ _ (l.star.1.trans
      ((l.star.2 _).mp ((l.all _).mp a).1).symm)) ((l.all _).mp a).2.symm
  intro X
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨j,d,y,q⟩ := l.star.subset x.2.1 (by rw [inter_eq_left.mpr x.1]; exact x.2.2)
    rw [inter_eq_left.mpr x.1] at q
    subst X
    have a := (l.all _).mpr ⟨d,y⟩
    exact ⟨_,List.mem_map.mpr ⟨_,a,rfl⟩,(t _ a).mp p⟩
  rintro ⟨v,a,z⟩
  obtain ⟨j,b,q⟩ := List.mem_map.mp a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
  exact ⟨l.position j b,(t _ b).mpr z⟩

theorem effective_first (c₁ : DNS.Spine.Stars K h) (u : End S c p)
    (b : Blind [] f g (slice S c)) :
    Effective K h S (ren (frame p) (Realizes K h S c)) f g := by
  have d (X) (m : Live h S X) :=
    u.test b m.1 (flat_choice c₁ m.2.1 m.2.2)
  intro X
  constructor
  · rintro ⟨m,t⟩
    obtain ⟨x,y,z⟩ := (d _ m).mp t
    exact ⟨frame p x,⟨x,⟨m,y⟩,rfl⟩,z⟩
  rintro ⟨_,⟨x,⟨m,y⟩,rfl⟩,z⟩
  exact ⟨m,(d _ m).mpr ⟨_,y,z⟩⟩

theorem effective_pair (s : DNS.Spine.Stars K h) (u : End S c p)
    (b : S.card = 2) :
    Effective K h S (ren (frame p) (Realizes K h S c)) f g := by
  apply effective_first s u
  intro x a y d
  rw [miss_nil]
  obtain ⟨i,j,n,rfl⟩ := card_eq_two.mp b
  have v : c i ≠ 0 ∨ c j ≠ 0 := by
    by_contra! l
    have t := u.norm
    have m : c ⬝ᵥ p = 0 := by
      rw [dotProduct_comm]
      exact (dot_on (b:=0) u.on (by simp [l])).trans (dotProduct_zero _)
    exact zero_ne_one (m.symm.trans t)
  have c₁ : c i*x i + c j*x j = 0 := by
    have q : ∑ r ∈ ({i,j} : Finset I), c r * x r = c ⬝ᵥ x :=
      sum_subset (subset_univ _) fun r _ t => by rw [a.1 _ t,mul_zero]
    rwa [sum_pair n,a.2] at q
  have c₂ : c i*y i + c j*y j = 0 := by
    have q : ∑ r ∈ ({i,j} : Finset I), c r * y r = c ⬝ᵥ y :=
      sum_subset (subset_univ _) fun r _ t => by rw [d.1 _ t,mul_zero]
    rwa [sum_pair n,d.2] at q
  have k : x i*y j = x j*y i := by
    rcases v with t|t
    · apply mul_left_cancel₀ t
      linear_combination (y j)*c₁ - (x j)*c₂
    apply mul_left_cancel₀ t
    linear_combination (x i)*c₂ - (y i)*c₁
  have w (z a : I → F) (m : On {i,j} a) :
      z ⬝ᵥ a = z i*a i + z j*a j := by
    rw [← sum_pair n (f:=fun r => z r*a r)]
    exact (sum_subset (subset_univ _) fun r _ t => by rw [m _ t,mul_zero]).symm
  rw [det,w _ _ a.1,w _ _ d.1,w _ _ a.1,w _ _ d.1]
  linear_combination (f i*g j-f j*g i)*k

end NR15.Root.Flag
