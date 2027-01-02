import NR15.Avenue.Trim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}


def extras (κ : Archive F (Fin n)) (f : ℕ → ℕ) (a b : Deck F n) (L : List (Stroke F n))
    (i : Fin n) (X : List (Fin n)) (u : ℕ) :=
  appeal κ f a b L i (lost a b L i u) (endAt a X i u) +
    lost a b L i u + unmarked a X i u

theorem Fate.line (q : Fate κ a b L χ π ρ i g f) (e : Firm a χ) (u₀ : u ≤ g i)
    (X : List (Fin n)) :
    Line κ a b L χ π ρ i g f X (lost a b L i u) (endAt a X i u) := by
  have l := end_le a X i u
  refine ⟨q,?_,?_⟩
  · intro d y
    have v := mem_Ico.mp y
    unfold lost at v
    exact ⟨by omega,by omega⟩
  intro d y
  have v := mem_Ico.mp y
  exact (touched_iff e (u₀.trans (q.closed.short _)) (v.2.trans_le l)).mpr v.2

theorem Fate.bound (q : Fate κ a b L χ π ρ i g f) (e : Firm a χ)
    (u₀ : u ≤ g i) (X : List (Fin n)) :
    Mouth.Bound a π i u (extras κ f a b L i X u) := by
  intro x
  have y := q.line e u₀ X
  have v := y.cover x
  have l := cover_split (a:=a) (π:=π) (i:=i) x
    (show lost a b L i u ≤ u from min_le_right ..) (end_le a X i u)
  unfold extras unmarked
  omega

theorem needs (q : Course χ a b L π ρ) (e : Firm a χ) (v : Sums b)
    (w : Whole κ b ρ) (s₀ : Closed a g) (X : List (Fin n)) (p : Mouth.Scale) (n₀ : 0 < n) :
    ∃ (h : Fin n) (f : ℕ → ℕ), Mouth.Chief p a g h ∧ Fate κ a b L χ π ρ h g f ∧
      ∀ i, Mouth.Chief p a g i →
        Mouth.Bound a π i (Mouth.cut p a g i)
          (extras κ f a b L h X (Mouth.cut p a g h)) := by
  choose f c using w
  have y (i) : Fate κ a b L χ π ρ i g (f i) := ⟨q,s₀,v,c i⟩
  let S := univ.filter (Mouth.Chief p a g)
  have s : S.Nonempty := by
    obtain ⟨h,_,k⟩ := exists_max_image univ (Mouth.cut p a g)
      ⟨⟨0,n₀⟩,mem_univ _⟩
    exact ⟨h,mem_filter.mpr ⟨mem_univ _,fun i => k i (mem_univ _)⟩⟩
  obtain ⟨h,z,m⟩ := exists_max_image S (fun j => extras κ (f j) a b L j X (Mouth.cut p a g j)) s
  refine ⟨h,f h,(mem_filter.mp z).2,y h,?_⟩
  intro i k x
  exact ((y i).bound e (Mouth.bounded ..) X x).trans
    (Nat.add_le_add_left (m i (mem_filter.mpr ⟨mem_univ _,k⟩)) _)


end NR15.Avenue
