import FastLDMI.Blocking.Pipe.Tree.Renewal

/-! Totality and amortized cost of aggregate occupied-site restoration. -/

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

theorem Queue.rebuild (a : Queue g A B k p q b U pkt z₀ z₁ as₀)
    (axis : Axis (Fin N)) (v : Permit θ N q C) :
    ∃ ll B₂ b₂ z₃ t, Renewed axis θ g A B k p q b C U pkt z₁ as₀ ll B₂ b₂ z₃ t := by
  induction as₀ generalizing B b z₁ with
  | nil => exact ⟨_,_,_,_,_,.nil a axis θ C⟩
  | cons j jobs ih =>
    obtain ⟨R,m,l,w,n,h⟩ := a.start axis v
    obtain ⟨r,J,b',z',t,y⟩ := ih (a.advance v h)
    exact ⟨_,_,_,_,_,y.cons v a h⟩

theorem Drawn.queue (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Flipped A (pivotMask S P (casesOf ll) id u v i j) p q z₀ z₁ pkt)
    (o : Alt B) (h : Stock g A B k p z₀ ll) (l : Placed p b ll)
    (r : b ≤ N) (y : N ≤ 2^k) (x : q ≤ N)
    (room : b + jobSize (demands P ll) ≤ N) :
    Queue g A B k p q b (pivotMask S P (casesOf ll) id u v i j) pkt z₀ z₁ (demands P ll) := by
  have z := d.chain
  rw [sites_bands] at z
  exact ⟨y,x,l.proper,room,l.distinct_demands r P,l.pieces z P,o,a.array,
    fun _ m => d.obligation a o h m⟩

end
end FastLDMI.Blocking.Tree
