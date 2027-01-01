import FastLDMI.Global.Seek.Reach

/-! # Both masks are downward closed -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Path
variable {Z : Store V K} {g' : V} {i₀ : V}

theorem Retained.old_down (a₀ : Retained D E T T' keep) (old : Forest P (inside E) T L)
    (m : Member E T ⟨C,h,q,.fork l φ x a⟩)
    (k : keep h C.card) (s : i ∈ sons C x.m) : keep i (part C x.m i).card := by
  obtain ⟨_,n,b⟩ := (a₀.old old m).mp k
  cases b with
  | @fork _ _ _ _ _ _ _ _ y _ _ _ r v =>
    have z : i ∈ sons C y.m := (Clay.groups r).symm ▸ s
    exact (a₀.old old (member_child m s)).mpr ⟨_,member_child n z,v _ z⟩

theorem Retained.new_down (a₀ : Retained D E T T' keep) (new : Forest Q (inside E) T' M)
    (m : Member E T' ⟨C,h,q,.fork l φ x a⟩)
    (k : keep h C.card) (s : i ∈ sons C x.m) : keep i (part C x.m i).card := by
  obtain ⟨_,n,b⟩ := (a₀.new new m).mp k
  cases b with
  | fork _ r v =>
    exact (a₀.new new (member_child m s)).mpr ⟨_,member_child n ((Clay.groups r) ▸ s),v _ s⟩

theorem Retained.excludes (a₀ : Retained D E T T' keep) (old : Forest P (inside E) T L)
    (m : Member E T A) (k : keep A.hub A.scope.card) : ∀ i ∈ A.scope, i ∉ D := by
  obtain ⟨_,_,b⟩ := (a₀.old old m).mp k
  exact b.safe.clean

end
end FastLDMI.Global.Seek
