import FastLDMI.Tier.Clip.Launch

/-! # Two genuinely different groups meet at each replacement -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


open Rewrite
variable {θ mate : V → V} {T : Finset (Fin n)} {e : V ≃ Fin n}
  {A : Matrix V V K} {v₀ : Reform.Archive K k n} {j₀ : ℕ}
  {X : Stream.Square K n k} {W : MM.Schur.Rect K k n}

def Buckets (Y : Bin V K) (x : Traverse.State V K) :=
  ∀ i j, Y.owner i = some j → x.m i = x.m j

theorem Buckets.advance (g : Buckets Y x) (d : Route.Step t x s y) : Buckets Y y :=
  fun _ _ p => d.finer (g _ _ p)

theorem Buckets.free (g : Buckets Y x) (d : Route.Step t x s y) (h : V) :
    ¬Pinned Y (y.part s.item.hub) h := by
  intro z
  cases d with
  | @openAt _ b a c l w p =>
    obtain ⟨_,_,_,_,_,r,_⟩ := p.old
    obtain ⟨i,u,v⟩ := r.split
    have f := (g i h (z i u)).trans (g _ h (z _ r.center)).symm
    rw [new_m (show y.m i = b from u),new_m (show y.m w.origin = b from r.center)] at f
    exact v f

theorem Normal.cell (g : Marked z e T v₀ j₀ u) (i : V) :
    region All u.m (u.m i) = Rewrite.cell (z.stage j₀) i := by
  ext j
  exact (and_iff_right trivial).trans g.iff

theorem Normal.child (g : Marked z e T v₀ α u) (h : area z α i) :
    region (area z α) u.m (u.m i) = region All u.m (u.m i) := by
  ext j
  exact ⟨fun y => ⟨trivial,y.2⟩,fun y => ⟨(next_closed z α (g.iff.mp y.2)).mpr h,y.2⟩⟩

end
end FastLDMI.Tier
