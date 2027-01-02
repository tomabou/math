import NR15.Span.Bound
import NR15.Tier.WaShared
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Leaflet

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}

def time (c : Deck F n) (x y : Fin n) :=
  ∑ l ∈ range (high c x), Ridge.duration (c.pole x) l * Balance.flag (bay c l x) y

theorem time_eq (v : Ridge.Aligned c) (x y : Fin n) :
    time c x y = Reach.share y c x := by
  apply sum_congr rfl
  intro l h
  have r : bay c l x = Ridge.zone c l x := by
    ext j
    exact ⟨fun h => h.2, fun t =>
      ⟨by rw [← v.parent j l t.1,t.2,v.parent x l (mem_range.mp h).le],t⟩⟩
  rw [r]
  rfl

theorem time_node (v : Node a j d s h P) (q : a x = j) (y : Fin n) :
    time (⟨a,h⟩ : Deck F n) x y =
     time (child d) x y + (h x).1 * Balance.flag (part a j) y := by
  unfold time
  rw [v.height q,sum_range_succ',first q]
  refine congrArg (· + (h x).1 * Balance.flag (part a j) y) (sum_congr rfl ?_)
  intro k a₀
  rw [v.bay_eq q (mem_range.mp a₀).le]
  change Ridge.duration (h x) (k+1) * _ = _
  rw [v.time_eq q (mem_range.mp a₀)]

def entire (κ : Replace.Packet F) (x y : Fin n) :=
  Radius.shared κ x y 0 κ.1

theorem by_push (z : Roll.Layer F) (κ : Replace.Packet F) (x y : Fin n) :
    entire (Collect.push z κ) x y = entire κ x y +
      if Collect.area z (Roll.pivot z) x.val ∧ Collect.area z (Roll.pivot z) y.val then
        ((z.2.2 (Roll.pivot z)).1 : ℤ) else 0 := by
  unfold entire Radius.shared Collect.push Collect.addLine
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl (fun j h => ?_)
    simp [Radius.amountAt,Old.area,Branched.orderTag,Spin.Archive.zone,Spin.Archive.flags,
      Branched.boundPacket,store,ite_eq_right (mem_range.mp h).ne] <;> split_ifs <;> first | rfl | contradiction
  simp [Radius.amountAt,Old.area,Branched.orderTag,Spin.Archive.zone,Spin.Archive.flags,
    Branched.boundPacket,store,Collect.line] <;> split_ifs <;> first | rfl | contradiction

end NR15.Leaflet
