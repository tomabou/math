import FastLDMI.Tier.Install.Tilt

/-! # Physical locality after a combined pivot and replay -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


variable {G : Type} {g : V → G} {dist : G → G → ℤ}

theorem shifted (y : Replay.Run z r e B X T v R) (a : Marked z e T v k u) :
    Preserves u.q (z.stage k).q (transport z e T v k le_rfl) := by
  have b := block_preserves (restrict_all e) (split_all _) y.top.1
  have h : z.prices e k ∘ e = (z.stage k).q := by
    ext i; change (z.stage k).q (e.symm (e i)) = _; simp
  rw [h] at b
  rw [a.price]
  exact b

theorem placed (y : Replay.Run z r e u₀.B X T v R) (a : Marked z e T v k u)
    (h : z.stage k = beginFrom u₀ Y) (w : Placed g dist u₀.toBed)
    (d : ∀ i, dist (g i) (g i) = 0)
    (t : ∀ i j k, dist (g i) (g k) ≤ dist (g i) (g j) + dist (g j) (g k)) :
    Placed g dist u.toBed := by
  have p (i : V) : g ((z.stage k).m i) = g i := by
    rw [h]; exact w.fixed _
  have m : Grouped g (transport z e T v k le_rfl) := by
    intro i j n
    change g (slot i) = g (slot j)
    rw [←p (slot i),←p (slot j)]
    exact congrArg g (Live.grouped y le_rfl n)
  refine ⟨fun i => (p _).symm.trans ((congrArg g (a.internal i)).trans (p i)),?_⟩
  have l := shifted y a
  rw [h] at l
  exact price_transfer m l (Rewrite.horizontal _ _ (Live.full y))
    (block_iso (restrict_all e) (split_all _) y.full_price.toIso)
    (Live.equation_top y a) (by rw [a.price,Live.sum_value y,h]) w.price d t


end
end FastLDMI.Tier.Install
