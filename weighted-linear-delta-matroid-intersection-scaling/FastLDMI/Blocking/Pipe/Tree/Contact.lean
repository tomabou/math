import FastLDMI.Blocking.Pipe.Tree.PortScreen

/-! Later physical ports annihilate an earlier band's interior candidates. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

theorem Placed.contact (a : Placed p b ll) (y : March g A S (sites ll) T)
    (m : X ∈ ll) (n : Y ∈ ll) (v : X.stamp < Y.stamp) :
    Cross A X.site.zone Y.site.zone X.site.normal (A X.site.pivot) := by
  have l : X.base < Y.base := Nat.lt_of_succ_lt_succ v
  induction ll generalizing S with
  | nil => cases m
  | cons Z l₀ ih =>
    obtain ⟨W,_,_,c,d⟩ := y.step
    rcases List.mem_cons.mp m with rfl|u <;> rcases List.mem_cons.mp n with rfl|w
    · exact (lt_irrefl _ l).elim
    · exact c.restrict Subset.rfl (d.member (List.mem_map.mpr ⟨Y,w,rfl⟩)).2.1
    · exact (l.not_ge (Y.positive.le.trans ((List.pairwise_cons.mp a.ordered).1 _ u))).elim
    exact ih (a.sublist (List.sublist_cons_of_sublist _ (List.Sublist.refl _))) d u w

theorem Suits.interior (h : X.Suits g A k) (c : X.bound ≤ N) (m : u ∈ X.band.via) :
    X.site.inside (X.vector u) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  rw [Group.vector,Group.known c]
  exact h.flag.inside i

theorem Placed.no_later (a : Placed p b ll) (r : b ≤ N)
    (y : March g A S (sites ll) T) (z : Stock g A B k p z₀ ll)
    (m : X ∈ ll) (u₀ : u ∈ X.band.via) (n : Y ∈ ll) (v : X.stamp < Y.stamp) :
    A Y.site.pivot ⬝ᵥ X.vector u = 0 := by
  have x := (z X m).suits
  have t := Suits.interior x ((a.limits _ m).2.trans r) u₀
  have c := (a.contact y m n v).swap x.flag.clean.alt
  have d := c.across t.1 (z Y n).suits.flag.active.mem
  rw [neg_dotProduct,t.2,neg_zero,mul_zero] at d
  exact d

end
end FastLDMI.Blocking.Tree
