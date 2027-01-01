import FastLDMI.Blocking.Pipe.Tier.Transfers

/-! The maximality test on all extensions uses only residual axes. -/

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

theorem push (c : Disjoint S (zones (ll++[X])))
    (first : Protect g A S T (zones (ll++[X])))
    (next : Protect g (Patch.corrected A pkt) (S \ P)
      (zones (ll++[X]) \ occupied ll S P u v i j) H) :
    Push g A S T (Patch.corrected A pkt) (S \ P) H (occupied ll S P u v i j) 1 := by
  intro ℓ Y J n r
  obtain ⟨D,δ,t,π⟩ := τ.step.valid
  have h : Trade g A S (zones (ll++[X])) {i,j} (realized ll S P u v) D :=
    ⟨d₀.clean.alt,δ,c,insert_subset d₀.source₁ (singleton_subset_iff.mpr d₀.source₂),
      d₀.result.1.1,card_pair d₀.two,d₀.result.1.2.1,t⟩
  have x := response_transfer (π.symm.sub (residue d₀ w τ c)) (next.transfer r)
  rw [d₀.term,occupied_eq,h.residue] at x
  have q := h.join x
  refine ⟨_,_,?_,?_,first.transfer q⟩
  · rw [occupied_eq];ext;simp;tauto
  · have z : Disjoint (realized ll S P u v) J :=
      disjoint_right.mpr fun _ m => (mem_sdiff.mp (x.inside m)).2
    rw [d₀.card,q.count,x.count,card_union_of_disjoint z]
    omega


end Carry

end
end FastLDMI.Blocking.Tree.Tier
