import FastLDMI.Blocking.Pipe.Tree.View

/-! A popped block cannot influence an earlier block, nor a later new block. -/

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

theorem View.remove (z : View s S (ll++[X]) b (.retire X b :: items))
    (a : Placed p b (ll++[X])) : View s S ll b items := by
  refine ⟨z.source,z.ordered,fun _ m => z.filled _ (.tail _ m),?_⟩
  intro i n d
  by_cases h : (Record.retire X b).covers i
  · have h' := z.filled _ (.head _) i h
    unfold Quiet
    rw [h',Record.slot]
    split
    · exact ⟨Nat.zero_le _,fun _ _ => .inr (Nat.succ_pos _)⟩
    refine ⟨le_rfl,fun Y m => .inl ?_⟩
    have r := smaller a Y m
    exact Nat.add_le_add_right (Y.positive.le.trans r) 1
  have y := z.absent i n fun e m => by
    rcases List.mem_cons.mp m with rfl|v
    · exact h
    exact d _ v
  exact ⟨y.1,fun _ k => y.2 _ (List.mem_append_left _ k)⟩

theorem View.push (z : View s S ll b items) (d : Placed b c rr) :
    View s S (ll++rr) c items := by
  refine ⟨z.source,z.ordered,z.filled,?_⟩
  intro i n h
  have v := z.absent i n h
  refine ⟨v.1.trans d.proper,?_⟩
  intro X m
  rcases List.mem_append.mp m with t|t
  · exact v.2 _ t
  exact .inr ((v.1.trans (d.limits X t).1).trans_lt (Nat.lt_succ_self _))

theorem View.skip (z : View s S ll b (.ask t₀ :: items)) : View s S ll (b+2) items := by
  refine ⟨z.source,z.ordered,fun _ m => z.filled _ (.tail _ m),?_⟩
  intro i n d
  by_cases h : (Record.ask t₀).covers i
  · unfold Quiet
    rw [z.filled _ (.head _) i h,Record.slot]
    exact ⟨Nat.zero_le _,fun _ _ => .inr (Nat.succ_pos _)⟩
  have y := z.absent i n fun e m => by
    rcases List.mem_cons.mp m with rfl|v
    · exact h
    exact d _ v
  exact ⟨y.1.trans (Nat.le_add_right ..),y.2⟩

end
end FastLDMI.Blocking.Tree
