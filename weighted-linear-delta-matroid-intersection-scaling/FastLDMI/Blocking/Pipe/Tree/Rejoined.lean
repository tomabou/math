import FastLDMI.Blocking.Pipe.Tree.Delivered

/-! The split order after a success discards only physically impossible entries. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

structure Protected (g : Fin N → Fin N) (A : Sq K N) (S T : Finset (Fin N))
    (ll : List (Group N K)) : Prop where
  chain : March g A (zones ll) (sites ll) ∅
  clean : Arms.Clean g A (zones ll)
  support : Protect g A S T (zones ll)

theorem Drawn.rejoin (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Flipped A (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (e : Route.Dual F S P l₀ r₀ Z)
    (h : R = livePart F Z S P ll) (o : Placed p b ll) (y : b ≤ N)
    (r : Fragments g A (occupied ll S P u v i j) pkt (demands P ll) rr) :
    Protected g (Patch.corrected A pkt) (S \ P)
      (zones (ll++[X]) \ occupied ll S P u v i j) (Tree.retained R P ll ++ rr) := by
  obtain ⟨res,E,x,z,m⟩ := d.delivered r
  have c := d.combined a.alt a.pivot e z (o.distinct_demands y P) d.keys m
  have f := d.retain a.alt a.pivot e z
  have u₀ : TF.sites (remain F Z S (domain S ll) P (owner ll) (bands ll)) =
      sites (Tree.retained R P ll) := by rw [← d.awaken h,sites_bands];rfl
  rw [u₀,← x,← sites_append] at c
  have w := at_end c
  have v := w ▸ c
  refine ⟨v,(d.flipped a).restrict (w ▸ f.sub) (zones_whole v),
    ⟨w ▸ f.sub,?_⟩⟩
  intro Y t T i b p
  rw [union_comm] at p
  exact w ▸ f.safe _ i b _ (by simpa using t) p

end
end FastLDMI.Blocking.Tree
