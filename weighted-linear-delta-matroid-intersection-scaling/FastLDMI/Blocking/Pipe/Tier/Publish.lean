import FastLDMI.Blocking.Pipe.Tier.Interactions

/-! Canonical live-row update after a clipped pivot. -/

namespace FastLDMI.Blocking.Tree.Tier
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

variable {s : Latch (Fin N)}
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

variable {s : Sheet N} {δ : Latch (Fin N)}

theorem afterP (cert : Scene s S ll b n items p) (w : Drawn g A S ll X u v (sheetRaw s z₀) l₀ r₀ P i j)
    (e : Route.Dual (sheetRaw s z₀) S P l₀ r₀ Z)
    (v₀ : Region g A S (zones (ll++[X])) δ V)
    (α : Turn A δ V (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (f : ∀ Y ∈ idle P ll, Y.Stored z₁) :
    Active.After (sheetRaw s z₀) (sheetRaw s z₁) Z S (domain S ll) P
      (domain (S \ P) (idle P ll)) := by
  refine ⟨idle_subset S P ll,subset_union_left,fun _ => w.duplicate e,?_,cert.active.upper z₁⟩
  intro a h l c d
  have t := mem_sdiff.mp d
  have y := (mem_union.mp t.1).resolve_left (fun x => t.2 (mem_sdiff.mp x).1)
  obtain ⟨Y,m,j'⟩ := label_iff.mp y
  have n := (mem_idle.mp m).1
  by_cases p : Y.stamp ≤ a.val
  · rw [cert.zero_tail n j' p z₁,cert.forward e w.best l n j' p]
  have x := lt_of_not_ge p
  have a' := (mem_sdiff.mp (idle_subset _ _ _ h)).1
  rw [cert.earlier_value n j' a' x (f Y m) α.array.rep]
  exact (Carry.external w v₀ α e l h m j' (fun b => p ((Group.via (cert.limit n) _).mp b).1)).symm

end
end FastLDMI.Blocking.Tree.Tier
