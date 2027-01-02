import NR15.Root.Reach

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


def emits (K : Matrix I I F) (p : I → F) := Kᵀ *ᵥ p

theorem emits_read (K : Matrix I I F) (p y : I → F) :
    emits K p ⬝ᵥ y = p ⬝ᵥ K *ᵥ y := by
  rw [emits,dotProduct_mulVec,← mulVec_transpose]

theorem on_axis (h : i ∈ S) : On S (axis F i) := On.single h _

theorem restrict_choice (a : DNS.AllOrNone h S) (v : Path.Choice h id Q) :
    Path.Choice h id (Q ∩ S) := by
  intro i t
  obtain ⟨u,m⟩ := mem_inter.mp t
  obtain ⟨j,c,z,p⟩ := v _ u
  exact ⟨j,c,z,fun k e => by rw [mem_inter,and_iff_left (a i m _ e),p _ e]⟩

theorem End.off (u : End S c p) (w : ∀ x ∈ slice S c, g ⬝ᵥ x = 0)
    (a : g ⬝ᵥ p = 0) : ∀ i ∈ S, g i = 0 := by
  intro i m
  have y := w _ (u.correction (on_axis m))
  rwa [dotProduct_sub,dot_axis,dotProduct_smul,a,smul_zero,sub_zero] at y

theorem End.barrier (u : End S c p)
    (s : DNS.Spine.Stars K h) (a : DNS.AllOrNone h S) : Barrier K h S (slice S c) := by
  refine ⟨fun _ q => q.1,⟨extend S (cut S c),extend_on _ _,?_,?_⟩,?_⟩
  · intro e
    have n := u.norm
    rw [dot_cut u.on,← cut_extend S (cut S c),e] at n
    rw [show cut S (0 : I → F) = 0 from rfl,zero_dotProduct] at n; exact zero_ne_one n
  · intro x t
    rw [dot_cut t.1,cut_extend,← dot_cut t.1]
    exact t.2
  intro Q r m
  obtain ⟨x,v,w,b⟩ := flat_choice s (restrict_choice a r) m c
  exact ⟨x,⟨v.1.mono inter_subset_right,w⟩,v,b⟩

def First (K : Matrix I I F) (S : Finset I) (c p : I → F) (M : List (Gate I F)) :=
  (∀ v ∈ M, v.1 ∈ slice S c ∧ v.2 = emits K p) ∧
  ∀ g, (∀ v ∈ M, g ⬝ᵥ v.1 = 0) → ∀ x ∈ slice S c, g ⬝ᵥ x = 0

theorem First.group (u : End S c p)
    (s : DNS.Spine.Stars K h) (a : DNS.AllOrNone h S) (m : S.Nonempty)
    (v : First K S c p M) : Group K h S (slice S c) M := by
  have nz (g) (x) (t : x ∈ slice S c) (d : g ⬝ᵥ x ≠ 0) : ∃ w ∈ M, g ⬝ᵥ w.1 ≠ 0 := by
    by_contra! n
    exact d (v.2 _ n _ t)
  refine ⟨u.barrier s a,fun _ m => (v.1 _ m).1,?_,?_⟩
  · intro b x t d e j
    obtain ⟨w,h,l⟩ := nz b x t d
    exact ⟨w,h,(v.1 _ h).2.trans (v.1 _ j).2.symm,l⟩
  intro z w l
  obtain ⟨i,g⟩ := m
  obtain ⟨j,y,t⟩ := s.arms i
  obtain ⟨x,q,n,d⟩ := flat_choice s (Path.one_choice (s.idem _) y t)
    ⟨h i,mem_insert_self ..⟩ c
  have k : On S x := q.1.mono (insert_subset (a i g _ (s.idem i))
    (singleton_subset_iff.mpr (a i g _ y)))
  obtain ⟨b,bn⟩ := nz_dot d
  obtain ⟨v₁,t₁,_⟩ := nz b x ⟨k,n⟩ bn
  have e := l _ t₁
  rw [(v.1 _ t₁).2,emits_read,dotProduct_comm] at e
  exact u.off (fun _ h => by rw [dotProduct_comm]; exact w _ h) e

end NR15.Root.Flag
