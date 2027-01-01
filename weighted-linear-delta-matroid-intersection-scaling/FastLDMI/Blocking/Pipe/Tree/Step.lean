import FastLDMI.Blocking.Pipe.Tree.Awarded

/-! One period, including a period with no accepted ticket. -/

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

def Push (g : Fin N → Fin N) (A : Sq K N) (S R : Finset (Fin N))
    (B : Sq K N) (T H : Finset (Fin N)) (U : Finset (Fin N)) (gain : ℕ) :=
  ∀ ℓ Y J n, Response g B T H ℓ Y J n →
    ∃ D E, D ∪ E = U ∪ (Y ∪ J) ∧
      U.card + (Y.card+J.card) = D.card+E.card ∧
      Response g A S R (ℓ+gain) D E (n+gain)

theorem Protect.push (h : Protect g A S R H) : Push g A S R A S H ∅ 0 := by
  intro ℓ Y J n r
  exact ⟨Y,J,by simp,by simp,h.transfer r⟩

theorem Drawn.push (d : Drawn g A S ll X u v F l₀ r₀ P i j)
    (a : Flipped A (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (c : Disjoint S (zones (ll++[X])))
    (first : Protect g A S T (zones (ll++[X])))
    (next : Protect g (Patch.corrected A pkt) (S \ P)
      (zones (ll++[X]) \ occupied ll S P u v i j) H) :
    Push g A S T (Patch.corrected A pkt) (S \ P) H (occupied ll S P u v i j) 1 := by
  intro ℓ Y J n r
  have h := d.price a c
  have x := next.transfer r
  rw [d.term,occupied_eq,h.residue] at x
  have q := h.join x
  refine ⟨_,_,?_,?_,first.transfer q⟩
  · rw [occupied_eq];ext;simp;tauto
  · have z : Disjoint (realized ll S P u v) J :=
      disjoint_right.mpr fun _ m => (mem_sdiff.mp (x.inside m)).2
    rw [d.card,q.count,x.count,card_union_of_disjoint z]
    omega

end
end FastLDMI.Blocking.Tree
