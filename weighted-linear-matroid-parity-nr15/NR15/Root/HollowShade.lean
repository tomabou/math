import NR15.Root.HollowContact

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

/-- Rank-one tests on a local coordinate space. -/
theorem scalar_of (p : ∀ y, Unseen S f y → y ⬝ᵥ g = 0) :
    ∃ t : F, ∀ i ∈ S, g i = t * f i := by
  by_cases e : ∀ i ∈ S, f i = 0
  · refine ⟨0, fun i m => ?_⟩
    have a := p (axis F i) ⟨On.single m _,by rw [dot_axis,e _ m]⟩
    rwa [axis_dot,← zero_mul (f i)] at a
  push Not at e
  obtain ⟨k,m,n⟩ := e
  refine ⟨g k / f k, fun i q => ?_⟩
  let y := axis F i - (f i / f k) • axis F k
  have h : Unseen S f y :=
    ⟨(On.single q 1).sub (on_scale (On.single m 1) _),by
      rw [dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,smul_eq_mul,
        div_mul_cancel₀ _ n,sub_self]⟩
  have w := p y h
  rw [sub_dotProduct,smul_dotProduct,axis_dot,axis_dot,smul_eq_mul,sub_eq_zero] at w
  rw [w,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]

def colors (E : J → Finset I) (s : J → I → F) := fun j => trim (E j) (s j)

structure Shade (K : Matrix I I F) (Q R : Finset I)
    (E : J → Finset I) (s : J → I → F) : Prop where
  alt : Alt K
  sub : Q ⊆ R
  inside : ∀ j, E j ⊆ Q
  cover : ∀ i ∈ Q, ∃ j, i ∈ E j
  apart : Pairwise (fun i j => Disjoint (E i) (E j))
  flat : ∀ j, Flat K (E j)
  wall : ∀ i j, i ≠ j → ∀ x y, Unseen (E i) (s i) x → Unseen (E j) (s j) y →
    link K x y = 0
  outer : ∀ k ∈ R, k ∉ Q → ∀ j x, Unseen (E j) (s j) x → (K *ᵥ x) k = 0

theorem Shade.room (b : Shade K Q R E s) : Rooms K Q E s (colors E s) := by
  refine ⟨b.inside,b.apart,?_,?_,?_,b.wall⟩
  · intro j y h
    ext k
    by_cases m : k = j
    · rw [m,mark,colors,trim_fst h.1,h.2]; rfl
    exact zero_disjoint (trim_on _ _) h.1 (b.apart m)
  · intro y _ a j
    have t : trim (E j) (s j) ⬝ᵥ trim (E j) y = 0 := by
      rw [trim_snd (trim_on _ _)]
      exact congrFun a j
    rwa [trim_fst (trim_on _ _)] at t
  intro y _ _ i m n
  obtain ⟨j,w⟩ := b.cover _ m
  exact False.elim (n j w)

end NR15.Root.Hollow
