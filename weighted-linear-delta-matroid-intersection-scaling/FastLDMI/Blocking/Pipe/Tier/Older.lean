import FastLDMI.Blocking.Pipe.Tier.Ledger

/-! Passing the archive invariant to a later chart. -/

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


theorem old_label (m : Placed p t rr) (r : t ≤ N) (y : elders c ll rr) (v : X ∈ rr)
    (w : i ∈ X.band.via) (d : i.val < c) : X ∈ ll := by
  have z := ((Group.via ((m.limits _ v).2.trans r) _).mp w).1
  unfold stamp at z
  exact y _ v (by omega)

theorem Port.older (h : Port T rr i u) (m : Placed p t rr) (r : t ≤ N) (y : elders c ll rr)
    (z : T ⊆ S) (d : i.val < c) : Port S ll i u := by
  cases h with
  | source e => exact .source (z e)
  | via e w => exact .via (old_label m r y e w d) w

theorem Current.start (l : Mosaic.Layout n ℓ N) (table : Wall.Data ℓ N K) (c : ℕ)
    (A : Sq K N) (S : Finset (Fin N)) (ll : List (Group N K)) :
    Current l table 0 c c c A A S ll := by
  refine ⟨le_rfl,le_rfl,?_,?_,fun _ _ _ => rfl⟩
  · intro X m j v Y u i e _ _
    simp [cut]
  intro X m j v _ i u _ _
  simp [head,cut,delta]

theorem Current.forward (s : Current l table h a b c A B S ll) (m : Placed p t rr)
    (r : t ≤ N) (y : elders c ll rr) (z : T ⊆ S) (u : c ≤ k)
    (g : ∀ i j : Fin N, j.val < c → head l table₀ h i j = head l table h i j)
    (e : Silent l table₀ h k) : Current l table₀ h a b k A B T rr := by
  have i₀ := s.ages.trans s.last
  refine ⟨s.ages,s.last.trans u,?_,?_,e⟩
  · intro X v j w Y f i t d p
    have l₀ := d.trans_le i₀
    exact s.lower _ (old_label m r y v w (lt_trans p l₀)) _ w _
      (old_label m r y f t l₀) _ t d p
  intro X v j w d i t i₁ d₁
  rw [g _ _ (d.trans_le s.last)]
  exact s.read _ (old_label m r y v w (d.trans_le s.last)) _ w d _ _
    (i₁.older m r y z (d₁.trans_le s.last)) d₁


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
