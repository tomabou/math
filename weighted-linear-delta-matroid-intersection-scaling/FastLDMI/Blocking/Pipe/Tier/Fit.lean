import FastLDMI.Blocking.Pipe.Tier.Bus

/-! Each selected packet fits after deleting locked pairs. The spare four axes come from the two kernel dimensions. -/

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

variable (d₀ : Drawn g A S ll X u v F l₀ r₀ P i j)
  (w : Region g A S (zones (ll++[X])) s V)
  (τ : Turn A s V (occupied ll S P u v i j) p q z₀ z₁ pkt)
namespace Carry
include d₀ w τ

theorem fits (h : a₀ ∈ demands P ll) :
    Work.Room s A (occupied ll S P u v i j) pkt a₀.group := by
  obtain ⟨f,y,_⟩ := d₀.demand a₀ h
  have e := d₀.selected_eq a₀ h
  have x := d₀.packet f
  rw [y,←e] at x
  have m : a₀.group.site.zone ⊆ zones (ll++[X]) := by
    have j := (d₀.member (d₀.area f)).2.1
    rw [y] at j
    exact j
  have sub := m.trans w.pairs
  refine ⟨⟨w.sound.toWell,fun i u l v j t => w.sound.unit i (sub u) l (sub v) j (sub t)⟩,?_⟩
  obtain ⟨_,_,_,_,_,seg,b,c⟩ := w.original
  rw [τ.size]
  apply Defect.local_rank seg w.sound d₀.clean.alt (w.live d₀)
    ((insert_subset d₀.source₁ (singleton_subset_iff.mpr d₀.source₂)).trans b)
    (d₀.result.1.1.trans c) d₀.result.1.2.1 occupied_eq _ x
  intro t n
  obtain ⟨a,b⟩ := mem_inter.mp n
  exact (mem_union.mp b).resolve_left (fun r => disjoint_left.mp d₀.singles (m a) r)


end Carry

end
end FastLDMI.Blocking.Tree.Tier
