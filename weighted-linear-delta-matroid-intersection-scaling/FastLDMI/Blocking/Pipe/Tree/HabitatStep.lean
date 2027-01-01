import FastLDMI.Blocking.Pipe.Tree.Habitat

/-! State transitions for one descent and one terminal removal. -/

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

theorem Habitat.top (a : Habitat g A B k p q z₀ S (ll++[X]) b) :
    Worn g A B k p z₀ X := a.stock X (by simp)

theorem Habitat.drop (a : Habitat g A B k p q z₀ S (ll++[X]) b)
    (w : b+2 ≤ N) : Habitat g A B k p q z₀ S ll (b+2) := by
  have s := pop a.chain
  exact ⟨clip_clean a.clean s,clip s,a.alt,a.physical,
    a.disjoint.mono_right (by rw [zones_append];exact subset_union_left),
    a.array,fun _ h => a.stock _ (List.mem_append_left _ h),
    (a.placed.sublist (List.sublist_append_left ..)).widen le_rfl (Nat.le_add_right ..),
    w,a.height,a.rank⟩

theorem Habitat.descent (a : Habitat g A B k p q z₀ S (ll++[X]) b)
    (f : Expanded axis g A B k p q b X.site.zone z₀ rr z₁ t)
    (w : b+X.size ≤ N) : Habitat g A B k p q z₁ S (ll++rr) (b+X.size) := by
  rw [a.top.suits.size] at w ⊢
  have y := replaceTail a.chain f.march
  have e := at_end y
  have x := List.sublist_append_left ll [X]
  have v := a.stock.extend a.placed a.le f.extend
  exact ⟨e ▸ a.clean,e ▸ y,a.alt,a.physical,e ▸ a.disjoint,f.array,
    Stock.append (fun _ h => v _ (x.subset h)) f.stock,
    (a.placed.sublist x).append f.slots,w,a.height,a.rank⟩

theorem Habitat.split (a : Habitat g A B k p q z₀ S (ll++[X]) b)
    (w : b+X.size ≤ N) (axis : Axis (Fin N)) :
    ∃ rr z₁ t, Expanded axis g A B k p q b X.site.zone z₀ rr z₁ t := by
  rw [a.top.suits.size] at w
  exact expand axis a.height a.alt a.array a.placed.proper a.rank a.top.support w
    a.top.suits.flag.clean a.top.agree

end
end FastLDMI.Blocking.Tree
