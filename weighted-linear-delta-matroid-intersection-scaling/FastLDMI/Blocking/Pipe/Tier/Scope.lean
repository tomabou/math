import FastLDMI.Blocking.Pipe.Tier.CopyMore

/-! The projection mask for replacement uses the whole unchosen chart, even if some groups are deleted afterwards. -/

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


structure Scope (sheet : Sheet N) (R S T : Finset (Fin N)) (ll : List (Group N K))
    (c : ℕ) (z : Physical N K) : Prop where
  row : ∀ i u, Port S ll i u → i.val < c → i ∈ R ∧ (sheet i).row.site = u
  col : ∀ X ∈ ll, ∀ j ∈ X.band.via, j.val < c →
    j ∈ R \ T ∧ z.Holds (sheet j).col.site (X.vector j)
  low : ∀ i ∈ R, i.val < c

theorem scope (d : Scene sheet S ll t c items p) (m : Placed p b rr) (r : b ≤ N)
    (u : elders c (Tree.idle P ll) rr) (z : ∀ X ∈ rr, X.Stored z₀) :
    Scope sheet (domain (S \ P) (Tree.idle P ll)) (S \ P) S rr c (rewind h z₀) := by
  have y := (idle_sublist P ll).subset
  refine ⟨?_,?_,?_⟩
  · intro i v e n
    have w := e.older m r u Subset.rfl n
    exact ⟨w.mem,(w.restrict sdiff_subset y).locate d⟩
  · intro X w j v n
    have a := old_label m r u w v n
    exact ⟨via_mem d sdiff_subset y a v,held d (y a) v (z _ w)⟩
  intro i v
  rcases mem_union.mp v with a|a
  · exact (d.below _ (sdiff_subset a)).trans_le (d.placed.proper.trans d.future)
  obtain ⟨X,m,j⟩ := label_iff.mp a
  exact (((Group.via (d.limit (y m)) _).mp j).2.trans_le (d.placed.limits _ (y m)).2).trans_le
    d.future

theorem Scope.balance (x : Scope sheet R S T ll c z₀) (v : z₀.Valid A pkt.index pkt.update)
    (e : Port S ll i u) (r : i.val < c)
    (m : X ∈ ll) (w : j ∈ X.band.via) (d : j.val < c) :
    delta (bundleOf sheet R T pkt) i j = cut A (Patch.corrected A pkt) u X j := by
  obtain ⟨r,y⟩ := x.row _ _ e r
  obtain ⟨t,u⟩ := x.col _ m _ w d
  have b := Change.selected v r t u
  rw [y] at b
  rw [bundleOf_value,cut,←b];abel


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
