import FastLDMI.Blocking.Pipe.Tree.Rejoined

/-! The untouched stack persists across repair of the selected submatrices. -/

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

theorem retained_sub (R P : Finset (Fin N)) (ll : List (Group N K)) :
    (retained R P ll).Sublist ll :=
  (awake_sublist ..).trans (idle_sublist ..)

theorem Drawn.installed (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Flipped A (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (o : Placed p b ll) (y : b ≤ N)
    (h : Stock g A B k p z₀ ll)
    (w : Renewed axis θ g A B k p q b C (occupied ll S P u v i j) pkt z₁
      (demands P ll) rr B₂ b₂ z₂ t) (R : Finset (Fin N)) :
    Stock g (Patch.corrected A pkt) B₂ k p z₂ (Tree.retained R P ll ++ rr) := by
  have e := d.chain
  rw [sites_bands] at e
  have u := d.keep a h
  have l := o.sublist (idle_sublist P ll)
  have v := u.extend l y w.extend
  have x := v.rework (B₁:=B₂) (fun Y m => w.stays _ (o.idle_job e m))
  exact (x.subset (awake_sublist R _).subset).append w.stock

variable {s : Sheet N} {items : List (Record N K)}

theorem Meeting.below (a : Meeting s S ll b n p items u v g A B k q z₀ X) :
    Below p (zones (ll++[X])) := by
  intro i h
  rw [zones_append,zones_cons,zones_nil,union_empty,a.ends.zone] at h
  rcases mem_union.mp h with v|v
  · obtain ⟨Y,y,m⟩ := mem_zones.mp v
    exact (a.stock _ y).support i m
  exact a.support _ v

end
end FastLDMI.Blocking.Tree
