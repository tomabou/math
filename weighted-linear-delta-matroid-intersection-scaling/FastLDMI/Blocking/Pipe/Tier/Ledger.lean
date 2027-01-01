import FastLDMI.Blocking.Pipe.Tier.Clear

/-! Intrinsic row addresses and the two independent ages of projected corrections. -/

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
variable {quota acc : ℕ} {f : Forecast N K} {y : Stack N K} {r₁ : Authority N K}
variable {l : Mosaic.Layout n ℓ N} {table table₀ : Wall.Data ℓ N K}
    {sheet : Sheet N} {items : List (Record N K)}
namespace Ledger
open Front Rewind


inductive Port (S : Finset (Fin N)) (ll : List (Group N K)) : Fin N → Fin N → Prop
  | source {i} : i ∈ S → Port S ll i i
  | via {i X} : X ∈ ll → i ∈ X.band.via → Port S ll i X.site.pivot

theorem Port.mem (e : Port S ll i u) : i ∈ domain S ll := by
  cases e with
  | source m => exact mem_union.mpr (.inl m)
  | via m v => exact mem_union.mpr (.inr (label_iff.mpr ⟨_,m,v⟩))

theorem Port.locate (e : Port S ll i u) (v : Scene sheet S ll b n items p) :
    (sheet i).row.site = u := by
  cases e with
  | source m => rw [v.active.source _ m]
  | via m z =>
    obtain ⟨_,_,h⟩ := v.row m
    rw [(h _ z).1]

theorem port (m : i ∈ domain S ll) : ∃ u, Port S ll i u := by
  rcases mem_union.mp m with t|t
  · exact ⟨_,.source t⟩
  obtain ⟨Y,k,w⟩ := label_iff.mp t
  exact ⟨_,.via k w⟩

def cut (A B : Sq K N) (u : Fin N) (X : Group N K) (j : Fin N) :=
  B u ⬝ᵥ X.vector j - A u ⬝ᵥ X.vector j

def Lower (a : ℕ) (A B : Sq K N) (ll : List (Group N K)) :=
  ∀ X ∈ ll, ∀ j ∈ X.band.via, ∀ Y ∈ ll, ∀ i ∈ Y.band.via,
    i.val < a → j < i → cut A B Y.site.pivot X j = 0

def Values (l : Mosaic.Layout n ℓ N) (table : Wall.Data ℓ N K) (h b : ℕ)
    (A B : Sq K N) (S : Finset (Fin N)) (ll : List (Group N K)) :=
  ∀ X ∈ ll, ∀ j ∈ X.band.via, j.val < b →
    ∀ i u, Port S ll i u → i.val < b → head l table h i j = cut A B u X j

def Silent (l : Mosaic.Layout n ℓ N) (table : Wall.Data ℓ N K) (h c : ℕ) :=
  ∀ i : Fin N, c ≤ i.val → ∀ j, head l table h i j = 0

structure Current (l : Mosaic.Layout n ℓ N) (table : Wall.Data ℓ N K) (h a b c : ℕ)
    (A B : Sq K N) (S : Finset (Fin N)) (ll : List (Group N K)) : Prop where
  ages : a ≤ b
  last : b ≤ c
  lower : Lower a A B ll
  read : Values l table h b A B S ll
  late : Silent l table h c


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
