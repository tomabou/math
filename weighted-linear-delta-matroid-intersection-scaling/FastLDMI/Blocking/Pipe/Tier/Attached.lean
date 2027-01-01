import FastLDMI.Blocking.Pipe.Tier.Fit

/-! Transport survey witnesses to the true pivot, rejoin, and return to the stored matrix. -/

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

theorem rejoin (a : Disjoint S (zones (ll++[X]))) (e : Route.Dual F S P l₀ r₀ Z)
    (h : R = livePart F Z S P ll) (o : Placed p b ll) (y : b ≤ N)
    (r : Fragments g A (occupied ll S P u v i j) pkt (demands P ll) rr) :
    Protected g (Patch.corrected A pkt) (S \ P)
      (zones (ll++[X]) \ occupied ll S P u v i j) (Tree.retained R P ll ++ rr) := by
  obtain ⟨D,δ,t,π⟩ := τ.step.valid
  obtain ⟨res,E,x,z,m⟩ := d₀.delivered r
  have e₀ (i₀ : Fin N) (k : i₀ ∈ P \ S) : (indexSites (owner ll) i₀).zone ⊆ V :=
    (d₀.member (d₀.area k)).2.1.trans w.pairs
  have sub (i₀ : Fin N) (k : i₀ ∈ P \ S) : res i₀ ⊆ V \ occupied ll S P u v i j := by
    obtain ⟨_,_,_,_,v⟩ := z _ k
    exact fun _ n => (sdiff_subset_sdiff (e₀ _ k) Subset.rfl) (((v _).mp n).1)
  have u₁ (i₀ : Fin N) (k : i₀ ∈ P \ S) :=
    Patch.survey_congr (π.symm.sub (sdiff_subset_sdiff (e₀ _ k) Subset.rfl)) δ (z _ k)
  have c := d₀.combined δ t e u₁ (o.distinct_demands y P) d₀.keys
    (fun _ k => (m _ k).congr (π.symm.sub (sub _ k)))
  have f := d₀.retain δ t e u₁
  have u₀ : TF.sites (remain F Z S (domain S ll) P (owner ll) (bands ll)) =
      sites (Tree.retained R P ll) := by rw [← d₀.awaken h,sites_bands];rfl
  rw [u₀,← x,← sites_append] at c
  have l := at_end c
  have v₁ := l ▸ c
  have m₀ : zones (Tree.retained R P ll ++ rr) ⊆ zones (ll++[X]) \ occupied ll S P u v i j :=
    l ▸ f.sub
  have b₀ := π.sub (m₀.trans (sdiff_subset_sdiff w.pairs Subset.rfl))
  refine ⟨v₁.congr b₀,(clean d₀ w τ).restrict m₀ (zones_whole v₁),⟨m₀,?_⟩⟩
  intro Y t T i b p
  have r := p.congr (π.sub ((union_subset_union t i).trans (residue d₀ w τ a)))
  rw [union_comm] at r
  exact l ▸ f.safe _ i b _ (by simpa using t) r

end Carry

end
end FastLDMI.Blocking.Tree.Tier
