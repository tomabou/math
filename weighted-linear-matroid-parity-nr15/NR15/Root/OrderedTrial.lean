import NR15.Root.Through

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


def Weak (h : I → I) (ρ : I → ℕ) (S T : Finset I) :=
  ∀ i ∈ S, i ∈ T ∨ ∃ j ∈ T, h j = h i ∧ ρ i < ρ j
def Live (h : I → I) (S T : Finset I) := T ⊆ S ∧ Path.Choice h id T ∧ T.Nonempty
def Realizes (K : Matrix I I F) (h : I → I) (S : Finset I) (f : I → F)
    (Q : Finset I) (x : I → F) := Live h S Q ∧ Ray K Q f x

abbrev Note (I F : Type) := (I → F) × Finset I
abbrev Sequence (I F : Type) := List (Note I F)
abbrev Menu (I F : Type) := Finset I → (I → F) → Prop
def Won (R : Menu I F) (g : I → F) (S : Finset I) := ∃ x, R S x ∧ g ⬝ᵥ x ≠ 0
def Lost (g : I → F) (A : Sequence I F) := ∀ v ∈ A, g ⬝ᵥ v.1 = 0

structure Ordered (h : I → I) (ρ : I → ℕ) (R : Menu I F) (A : Sequence I F) : Prop where
  skip : ∀ a, Lost a A → ∀ S, ¬Won R a S
  found : ∀ P v D, A = P ++ v :: D → ∀ a, Lost a P → a ⬝ᵥ v.1 ≠ 0 → Won R a v.2
  forward : ∀ P v D, A = P ++ v :: D → ∀ a, Lost a P → a ⬝ᵥ v.1 ≠ 0 →
    ∀ T, Weak h ρ v.2 T → Won R a T → T = v.2

variable {ρ : I → ℕ} {R : Menu I F} {A P B : Sequence I F} {v : Note I F}

theorem Weak.refl (h : I → I) (ρ : I → ℕ) (S : Finset I) : Weak h ρ S S :=
  fun _ m => Or.inl m

theorem Weak.left {z' : Finset I} (e : DNS.AllOrNone h S)
    (p : Q ⊆ S) (a : Weak h ρ (Q ∪ U) z') :
    Weak h ρ Q (z' ∩ S) := by
  intro i m
  rcases a _ (mem_union_left _ m) with n|⟨j,g,u,k⟩
  · exact .inl (mem_inter.mpr ⟨n,p m⟩)
  exact .inr ⟨j,mem_inter.mpr ⟨g,e _ (p m) _ u⟩,u,k⟩

theorem Won.hit (u : Won (Realizes K h S f) g Q) : Live h S Q ∧ Hit K Q f g := by
  obtain ⟨_,⟨p,v⟩,m⟩ := u
  exact ⟨p,v.test.mpr m⟩

theorem won_iff (s : DNS.Spine.Stars K h) :
    Won (Realizes K h S f) g Q ↔ Live h S Q ∧ Hit K Q f g := by
  refine ⟨Won.hit,?_⟩
  rintro ⟨m,t⟩
  obtain ⟨x,a,b⟩ := t.ray (flat_choice s m.2.1 m.2.2)
  exact ⟨x,⟨m,a⟩,b⟩

theorem Lost.sub (p : Lost a A) (q : Lost b A) (r : F) :
    Lost (a - r • b) A :=
  fun v m => by rw [sub_dotProduct,smul_dotProduct,p _ m,q _ m,smul_zero,sub_zero]

theorem Ordered.stable (u : Ordered h ρ R A) (s : A = P ++ v :: B)
    (p : Lost a P) (n : a ⬝ᵥ v.1 ≠ 0)
    (l : ∀ X y z, R X y → R X z → ∃ t : F, z = t • y)
    (q : Lost b P) (w : Weak h ρ v.2 T) (m : Won R b T) :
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
    obtain ⟨z',u',d'⟩ := u.found _ _ _ s _ (p.sub q r) (nz r)
    obtain ⟨r',rfl⟩ := l _ _ _ (y ▸ g) u'
    exact (d' (by unfold r; rw [dotProduct_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul (a ⬝ᵥ x / (b ⬝ᵥ x)),
      div_mul_cancel₀ _ d,sub_self,smul_zero])).elim
  exact ⟨u.forward _ _ _ s _ q z _ w m,z⟩

end NR15.Root.Flag
