import FastLDMI.Global.Seek.Mirror

/-! # Finding a surviving interior in the new forest -/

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

def Found (E : Finset V) (T : Store V K) (s : Path.Frame V K) :=
  ∃ q l φ, Member E T ⟨s.area,s.hub,q,.fork l φ s.below.toBed s.below.nodes⟩

theorem found_line {s : Path.Frame V K} (y : Forest Q (inside E) T L)
    (m : Member E T ⟨C,h,q,t⟩) (p : i ∈ C)
    (z : s ∈ line i C h t) : Found E T s := by
  induction t generalizing C h q with
  | point | pair => simp [line] at z
  | fork l φ x a ih =>
    rcases List.mem_cons.mp (show s ∈ _::_ from by simpa only [line] using z) with rfl|u
    · exact ⟨_,_,_,m⟩
    obtain ⟨_,b⟩ := live_surface (m.live y)
    exact ih _ (member_child m (source b p)) (mem_part.mpr ⟨p,rfl⟩) u

theorem found {s : Path.Frame V K} (y : Forest Q (inside E) T L)
    (p : i ∈ E) (z : s ∈ path E T i) : Found E T s :=
  found_line y ⟨_,source y.toSurface p,.self _⟩ (mem_part.mpr ⟨p,rfl⟩) z

theorem found_child (y : Forest Q (inside E) T L)
    (z : Found E T ⟨C,h,⟨x,a⟩⟩) (p : i ∈ C) :
    Member E T (family C x.m x.q a (x.m i)) := by
  obtain ⟨r,l,φ,m⟩ := z
  change Member E T ⟨C,h,r,.fork l φ x a⟩ at m
  obtain ⟨_,s⟩ := live_surface (m.live y)
  exact member_child m (source s p)

end
end FastLDMI.Global.Seek
