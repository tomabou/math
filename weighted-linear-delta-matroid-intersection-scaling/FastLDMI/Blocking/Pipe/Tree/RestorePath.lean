import FastLDMI.Blocking.Pipe.Tree.Retained

/-! The post-success habitat and its exact amortized reservation. -/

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

variable {s : Sheet N} {items : List (Record N K)}

theorem Renewed.reservation
    (w : Renewed axis θ g A B k p q b C U pkt z₁ (demands P ll) rr B₂ b₂ z₂ t)
    (R : Finset (Fin N)) :
    b ≤ b₂ ∧ b₂ + reserve (retained R P ll ++ rr) ≤ b + reserve ll ∧
      reserve (retained R P ll ++ rr) + jobSize (demands P ll) ≤ reserve ll := by
  have h := w.extent
  have x := w.small
  have v := w.payment
  have u := idle_reserve P R ll
  rw [retained,reserve_append]
  omega

theorem Drawn.restored (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (m : Meeting s S ll b n p items u v g A B k q z₀ X)
    (a : Flipped A (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (e : Route.Dual F S P l₀ r₀ Z)
    (h : R = livePart F Z S P ll)
    (w : Renewed axis θ g A B k p q n C (occupied ll S P u v i j) pkt z₁
      (demands P ll) rr B₂ b₂ z₂ t) (l : b₂ ≤ N) (x : N ≤ 2^k) (q₀ : q ≤ N) :
    Habitat g (Patch.corrected A pkt) B₂ k p q z₂ (S \ P)
      (Tree.retained R P ll ++ rr) b₂ := by
  have y := m.visit.now
  have b := y.placed.widen le_rfl y.future
  have z := d.rejoin a e h b y.cap w.phases
  exact ⟨z.clean,z.chain,w.alt,y.below.mono sdiff_subset,
    m.outside.mono sdiff_subset (z.support.sub.trans sdiff_subset),w.array,
    d.installed a b y.cap m.stock w R,(b.sublist (retained_sub ..)).append w.placed,
    l,x,q₀⟩

end
end FastLDMI.Blocking.Tree
