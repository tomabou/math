import NR15.Root.Loose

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

variable {n : ℕ}
def RowOf (S T : Finset I) (K : Matrix I I F) (j : I) :=
  j ∈ T ∧ ∀ t ∈ T, ∀ i ∈ S, K j i = 0 → K t i = 0

theorem Cross.physical (a : Alt K) (u : Path.RankOne K S T)
    (v : Disjoint S T) (r : RowOf S T K j) :
    ∃ d, Cross K S T (K j) d ∧ d j ≠ 0 := by
  obtain ⟨c,d,g⟩ := u
  by_cases h : d j = 0
  · refine ⟨fun _ => 1,⟨a,v,?_⟩,one_ne_zero⟩
    intro k y i m
    have t : K j i = 0 := by rw [g _ m _ r.1,h,zero_mul]
    rw [t,mul_zero,r.2 _ y _ m t]
  refine ⟨fun k => d k / d j,⟨a,v,?_⟩,by simp [h]⟩
  intro k y i m
  rw [g _ m _ r.1,g _ m _ y,← mul_assoc,div_mul_cancel₀ _ h]

theorem RowOf.dark (u : RowOf S T K j) (v : Reached K h S (K j) S L U) :
    Sealed K U T :=
  fun _ t _ q => u.2 _ t _ (v.narrow q) (v.dark _ q)

theorem RowOf.pick (u : Path.RankOne K S T) (v : T.Nonempty) :
    ∃ j, RowOf S T K j := by
  by_cases e : Exit K S T
  · obtain ⟨k,l,n⟩ := e
    obtain ⟨c,d,g⟩ := u
    obtain ⟨i,m,t⟩ := n
    rw [g _ m _ l] at t
    refine ⟨k,l,?_⟩
    intro j y i b e
    rw [g _ b _ l] at e
    rw [g _ b _ y,(mul_eq_zero.mp e).resolve_left (mul_ne_zero_iff.mp t).1,mul_zero]
  obtain ⟨k,l⟩ := v
  exact ⟨k,l,fun j y i b _ => by_contra fun z => e ⟨j,y,i,b,z⟩⟩

theorem middle (s : Stars K h) (p : S ⊆ T)
    (u : Path.RankOne K S (T \ S)) (d : S.card ≤ n)
    (r : RowOf S (T \ S) K j) (v : Reached K h S (K j) S L U)
    (z : OrderedParts K h n U M ∅) :
    OrderedParts K h n T (L++M) (T \ S) := by
  obtain ⟨w,a,g⟩ := Cross.physical s.form u disjoint_sdiff r
  have y := v.cross s a d ⟨j,r.1,g⟩
  rw [union_sdiff_of_subset p] at y
  have b := z.pad (a.apart.mono_left v.narrow) (r.dark v) s
  rw [empty_union] at b
  exact y.append b

theorem final_unit (s : Stars K h) (o : AllOrNone h S)
    (p : i ∈ S) (v : ∀ j ∈ S, h j = h i) (n : ℕ) :
    OrderedParts K h n S [.second S (h i)] ∅ := by
  have y := second_section (K:=K) (n:=n)
    (show UnitStar h (h i) S from
      ⟨s.idem i,fun j => ⟨v _,fun t => o _ p _ t⟩⟩)
    (Subset.refl _) (fun u m => s.inside _ _ ((v u m).trans (s.idem _).symm))
  rwa [sdiff_self] at y

end NR15.Root.Flag
