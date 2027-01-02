import NR15.Root.SegmentFlag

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
variable {D E : Finset T} {u v w₀ : ↥T → F} {o : AllOrNone h T}
  {a₀ : ∀ i, h (h i) = h i}

variable {m n : ℕ} {b₀ : Section T F}

theorem unit_lift (o : AllOrNone h T) (s : Stars K h) {i : T}
    (a : UnitStar (owner o s.idem) i D) : UnitStar h i.val (castOut D) :=
  Section.Cert.lift (m:=.second D i) o s a

theorem small_lift (o : AllOrNone h T) (s : Stars K h)
    (a : Small n (owner o s.idem) b₀) : Small n h b₀.lift := by
  cases b₀ with
  | second => trivial
  | first =>
    rcases a with m|y
    · exact .inl (by rwa [Spine.cast_card])
    exact .inr (unit_lift o s y)

theorem useful_lift (o : AllOrNone h T) (s : Stars K h)
    (a : Useful (within T K) (owner o s.idem) D b₀) :
    Useful K h (castOut D) b₀.lift := by
  cases b₀ with
  | second => trivial
  | first =>
    rcases a with ⟨i,m,j,p,q⟩|y
    · exact .inl ⟨i.val,(mem_out _).mpr m,j.val,(mem_out _).mpr p,q⟩
    exact .inr (unit_lift o s y)

theorem OrderedParts.lift (o : AllOrNone h T) (s : Stars K h)
    {L : List (Section T F)}
    (a : OrderedParts (within T K) (owner o s.idem) n D L E) :
    OrderedParts K h n (castOut D) (L.map Section.lift) (castOut E) := by
  induction a with
  | nil => exact .nil _
  | @cons b T S L v y k z l t ih =>
    rw [List.map_cons]
    refine .cons (v.lift o s) (by rw [Section.lift_axes]; exact image_mono _ y)
      (small_lift o s k) ?_ ?_ ?_
    · rw [Section.lift_axes,← cast_sdiff]
      exact useful_lift o s z
    · rw [Section.lift_axes,← cast_sdiff]
      exact Section.lift_later l
    rwa [Section.lift_axes,← cast_sdiff]

theorem OrderedParts.lift_full (o : AllOrNone h T) (s : Stars K h)
    {L : List (Section T F)}
    (a : OrderedParts (within T K) (owner o s.idem) n univ L ∅) :
    OrderedParts K h n T (L.map Section.lift) ∅ := by
  simpa only [cast_full,show castOut (∅ : Finset ↥T) = ∅ from image_empty _] using a.lift o s

theorem OrderedParts.grow {L : List (Section I F)}
    (a : OrderedParts K h n T L S) (u : n ≤ m) :
    OrderedParts K h m T L S := by
  induction a with
  | nil => exact .nil _
  | @cons b T S L v y k z l t ih =>
    refine .cons v y ?_ z l ih
    cases b with
    | second => trivial
    | first =>
      rcases k with e|e
      · exact .inl (e.trans u)
      exact .inr e

end NR15.Root.Flag
