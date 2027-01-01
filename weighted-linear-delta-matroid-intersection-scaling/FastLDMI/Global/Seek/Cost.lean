import FastLDMI.Global.Seek.Down

/-! # Unmarked retirements on a single axis -/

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

def retired (D : Finset V) (keep : Mask V) (C : Finset V) (h : V) :=
  if (C ∩ D).Nonempty then 0 else if keep h C.card then 0 else 1

def lost (D : Finset V) (keep : Mask V) (i : V) (C : Finset V) (h : V) : Twig V K → ℕ
  | .point | .pair .. => 0
  | .fork _ _ b a =>
    retired D keep C h + lost D keep i (part C b.m (b.m i)) (b.m i) (a (b.m i))

theorem linked (a₀ : Retained D E T T' keep) (old : Forest P (inside E) T L)
    (m : Member E T ⟨C,h,q,t⟩) (p : i ∈ C)
    (k : keep h C.card) : lost D keep i C h t = 0 := by
  induction t generalizing C h q with
  | point | pair => rfl
  | fork l φ x a ih =>
    obtain ⟨_,s⟩ := live_surface (m.live old)
    rw [lost,ih _ (member_child m (source s p)) (mem_part.mpr ⟨p,rfl⟩)
        (a₀.old_down old m k (source s p))]
    simp [retired,k]

theorem zero (a₀ : Retained D E T T' keep) (old : Forest P (inside E) T L)
    (m : Member E T ⟨C,h,q,t⟩) (n : Member E T' ⟨C,g,r,t'⟩)
    (z : Quiet.Retains D (inside C) h g t t') (s : Still D C q r)
    (p : i ∈ C) : lost D keep i C h t = 0 :=
  linked a₀ old m p ((a₀.old old m).mpr ⟨_,n,retains_match z s⟩)

end
end FastLDMI.Global.Seek
