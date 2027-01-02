import NR15.Root.Boards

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

open DNS.Spine DNS
variable {X Y Z : Finset I} {W : Set (I → F)}
  {L M : List (Section I F)} {l : Section I F}

variable {n : ℕ} {χ : I → Bool}
theorem second_section (a : UnitStar h i S) (v : S ⊆ T)
    (t : ∀ u ∈ T, K u i = 0) :
    OrderedParts K h n T [.second S i] (T \ S) := by
  refine .cons a v trivial trivial ?_ (.nil _)
  intro x m j y
  obtain rfl : x = axis F i := m
  rw [dot_axis,t _ (mem_sdiff.mp y).1]

theorem first_section (a : UnitStar h i S) (v : S ⊆ T) (s : Stars K h)
    (u : c i = 1) (t : ∀ j ∈ S, ∀ z ∈ T, K z j = c j * K z i) :
    OrderedParts K h n T [.first S i c] (T \ S) := by
  refine .cons ⟨unit_closed a,⟨on_axis a.mem,by rw [dot_axis,u]⟩,a.filled s u⟩ v
    (.inr a) (.inr a) ?_ (.nil _)
  intro x m j y
  rw [dotProduct_comm,dot_on (b:=K j i • c) m.1 (fun k p => by
      rw [t _ p _ (mem_sdiff.mp y).1,Pi.smul_apply,smul_eq_mul,mul_comm]),
    dotProduct_smul,dotProduct_comm,m.2,smul_zero]

theorem loose_unit (s : Stars K h) (a : UnitStar h i S) (v : S ⊆ T)
    (m : FreeAt K h χ T i) (n : ℕ) :
    ∃ b, OrderedParts K h n T [b] (T \ S) := by
  unfold FreeAt at m
  rw [a.1] at m
  by_cases u : ∀ j ∈ T, K j i = 0
  · exact ⟨_,second_section a v u⟩
  have r := m.resolve_left u
  push Not at u
  obtain ⟨j,y,q⟩ := u
  let c := fun k => K j k / K j i
  refine ⟨_,first_section a v s (show c i = 1 from div_self q) ?_⟩
  intro k d z t
  obtain ⟨_,_,b,m⟩ := r _ (v d) ((a.2 _).mp d)
  unfold c
  rw [m _ y,m _ t,mul_div_cancel_right₀ _ q]

theorem loose (s : Stars K h) (b : AllOrNone h S) (v : S ⊆ T)
    (m : ∀ i ∈ S, FreeAt K h χ T i) (n : ℕ) :
    ∃ L, OrderedParts K h n T L (T \ S) := by
  induction S using Finset.strongInductionOn generalizing T
  rename_i S ih
  rcases S.eq_empty_or_nonempty with rfl|⟨i,u⟩
  · exact ⟨[],by rw [sdiff_empty]; exact .nil _⟩
  let B := univ.filter (fun j => h j = h i)
  have l : UnitStar h (h i) B := ⟨s.idem _,fun _ => by simp [B]⟩
  have w : B ⊆ S := fun _ t => b i u _ ((l.2 _).mp t)
  obtain ⟨e,g⟩ := loose_unit s l (w.trans v) (m _ (w l.mem)) n
  have x : S \ B ⊂ S :=
    ⟨sdiff_subset,fun t => (mem_sdiff.mp (t (w l.mem))).2 l.mem⟩
  obtain ⟨L,r⟩ := ih _ x (T:=T \ B) (fun j y k q =>
    mem_sdiff.mpr ⟨b _ (mem_sdiff.mp y).1 _ q,
      fun e => (mem_sdiff.mp y).2 (unit_closed l k e j q.symm)⟩)
    (sdiff_subset_sdiff v (Subset.refl _)) (by
      intro j p
      rcases m j (mem_sdiff.mp p).1 with a|a
      · exact .inl fun k t => a k (mem_sdiff.mp t).1
      refine .inr ?_
      intro k t q
      obtain ⟨u,d,b,l⟩ := a _ (mem_sdiff.mp t).1 q
      exact ⟨u,d,b,fun _ c => l _ (mem_sdiff.mp c).1⟩)
  have h₁ : (T \ B) \ (S \ B) = T \ S := by
    ext j
    simp only [mem_sdiff]
    have : j ∈ B → j ∈ S := fun k => w k
    tauto
  rw [h₁] at r
  exact ⟨_,g.append r⟩

end NR15.Root.Flag
