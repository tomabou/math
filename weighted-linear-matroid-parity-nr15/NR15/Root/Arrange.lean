import NR15.Root.PeelOff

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

theorem exit_or_start (s : Stars K h) (v : l.Cert K h)
    (u : l.W ⊆ Space K h T c) :
    Exit K l.axes (T \ l.axes) ∨ ∃ j ∈ l.axes, c j ≠ 0 := by
  by_contra z
  unfold Exit at z
  push Not at z
  obtain ⟨i,m,X,d,t⟩ := on_space s v u
  have n : i ∈ X := by
    by_contra r
    obtain ⟨y,w,q,e⟩ := flat_choice s d.2.1 d.2.2 c
    exact e (t y w q (by rw [axis_dot]; exact w.1 _ r))
  obtain ⟨y,w,q,e⟩ := flat_choice s (restrict_choice v.closed d.2.1)
    (show (X ∩ l.axes).Nonempty from ⟨i,mem_inter.mpr ⟨n,m⟩⟩) (axis F i)
  have k := w.1.mono inter_subset_right
  apply e
  refine t y ⟨w.1.mono inter_subset_left,?_⟩ ?_ q
  · intro j h
    by_cases r : j ∈ l.axes
    · exact w.2 _ (mem_inter.mpr ⟨h,r⟩)
    exact Sealed.dot (K:=K) (S:=l.axes) (U:=T \ l.axes) z.1 j
      (mem_sdiff.mpr ⟨d.1 h,r⟩) k
  rw [dotProduct_comm,dot_on (b:=0) k z.2,dotProduct_zero]

def Small (a : ℕ) (h : I → I) : Section I F → Prop
  | .first S i _ => S.card ≤ a ∨ UnitStar h i S
  | .second .. => True

inductive OrderedParts (K : Matrix I I F) (h : I → I) (a : ℕ) :
    Finset I → List (Section I F) → Finset I → Prop where
  | nil (T : Finset I) : OrderedParts K h a T [] T
  | cons {b : Section I F} {T S : Finset I} {L : List (Section I F)} (v : Section.Cert K h b)
      (part : b.axes ⊆ S) (fit : Small a h b)
      (use : Useful K h (S \ b.axes) b)
      (later : Later K b.W (S \ b.axes))
      (rest : OrderedParts K h a (S \ b.axes) L T) :
      OrderedParts K h a S (b::L) T

variable {n : ℕ}

theorem OrderedParts.append (a : OrderedParts K h n S L T)
    (b : OrderedParts K h n T M U) : OrderedParts K h n S (L++M) U := by
  induction a with
  | nil => exact b
  | cons v p f u k a ih => exact .cons v p f u k (ih b)

theorem OrderedParts.closed (a : OrderedParts K h n S L T) (b : AllOrNone h S) :
    AllOrNone h T := by
  induction a with
  | nil => exact b
  | cons v p f u k a ih =>
    apply ih
    intro i m j t
    obtain ⟨c,d⟩ := mem_sdiff.mp m
    exact mem_sdiff.mpr ⟨b _ c _ t,fun e => d (v.closed _ e _ t.symm)⟩

theorem OrderedParts.narrow (a : OrderedParts K h n S L T) : T ⊆ S := by
  induction a with
  | nil => exact Subset.refl _
  | cons v p f u k a ih => exact ih.trans sdiff_subset

theorem Reached.narrow (a : Reached K h X c S L T) : T ⊆ S := by
  induction a with
  | stop => exact Subset.refl _
  | head v p f u a ih => exact ih.trans sdiff_subset

theorem Reached.dark (a : Reached K h X c S L T) : ∀ i ∈ T, c i = 0 := by
  induction a with
  | stop _ z => exact z
  | head _ _ _ _ _ ih => exact ih

end NR15.Root.Flag
