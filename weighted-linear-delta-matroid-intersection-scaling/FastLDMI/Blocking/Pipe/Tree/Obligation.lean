import FastLDMI.Blocking.Pipe.Tree.Preserved

/-! Physical projection requirements for one occupied group. -/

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

structure Obligation (g : Fin N → Fin N) (A B : Sq K N) (U : Finset (Fin N))
    (p : ℕ) (z₀ : Physical N K) (pkt : Physical.Packet K N) (Y : Group N K) : Prop where
  given : Patch.Given g A B Y.site U z₀ pkt
  size : Y.size = Y.site.zone.card
  support : Y.Support p

theorem Obligation.change (d : Obligation g A B U p z₀ pkt Y) (x : Alt B₁)
    (h : Arms.Agree B B₁ Y.site.zone) : Obligation g A B₁ U p z₀ pkt Y :=
  ⟨{ d.given with saved := agree_trans d.given.saved h, alt := x },d.size,d.support⟩

theorem Obligation.hit (d : Obligation g A B U p z₀ pkt Y) :
    (Restore.selected U Y.site).Nonempty := d.given.used.packet.nonempty

theorem Obligation.nonempty (d : Obligation g A B U p z₀ pkt Y) :
    Y.site.zone.Nonempty := d.hit.mono d.given.used.packet.sub

theorem Drawn.obligation (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Flipped A (pivotMask S P (casesOf ll) id u v i j) p q z₀ z₁ pkt)
    (o : Alt B) (b : Stock g A B k p z₀ ll) (m : a₀ ∈ demands P ll) :
    Obligation g A B (pivotMask S P (casesOf ll) id u v i j) p z₀ pkt a₀.group := by
  have t := b _ (demand_info m).1
  obtain ⟨f,y,w⟩ := d.demand _ m
  have e := d.selected_eq _ m
  have x := d.packet f
  rw [y,←e] at x
  refine ⟨⟨a.old.rep,fun _ r => a.old.originals _ (t.support _ r),t.agree,o,a.valid,
    x,t.suits.flag.clean,?_⟩,t.suits.size,t.support⟩
  have h := (d.member (d.area f)).2.1
  rw [y] at h
  apply (d.flipped a).restrict (sdiff_subset_sdiff h Subset.rfl)
  have r := t.suits.flag.active.whole.diff x.packet.whole
  simpa [Group.band,Restore.selected] using r

end
end FastLDMI.Blocking.Tree
