import NR53.AlarmFrameCells
import NR53.PilotTape
import NR53.NextData

/-! The physical table has a zeroth row for the source. Other axes have the same shifted address in both orientations. Routing uses only direction metadata. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {e : Front.Data F} {y₀ : MapData F} {B : Grid F}

def mapped (e : Front.Data F) (y₀ : MapData F) : Routing :=
  (tab 0 (e.1.2+1) (fun j => if j = e.1.2 then 0 else j+1),
   tab 0 e.1.1 (fun i => i+1),
   tab 0 (e.1.1+1) (fun i => if i = 0 then 0 else markAt y₀ (i-1)+1))

abbrev routeOf (a : Drive F) := mapped a.1.1 (rootMap a)

def Between (a : Drive F) (B : Grid F) :=
  (∀ i < a.1.1.1.1, B 0 (i+1) = raySource a.1.1 (rootMap a) i) ∧
  ∀ j < a.1.1.1.2, ∀ i < a.1.1.1.1, markAt (rootMap a) j ≠ markAt (rootMap a) i →
    B (j+1) (i+1) = bend a.1.1 (rootMap a) j i

theorem routeOf_ok (e : shape u a) (l : a.1.1.1.2 ≤ a.1.1.1.1) :
    WithinBoard u (routeOf a) (a.1.1.1.1+1) := by
  rw [WithinBoard,e.1,e.2]
  constructor
  · intro j r
    simp only [routeOf,mapped,tab_in _ _ r]
    split <;> omega
  · intro i r
    simp only [routeOf,mapped,tab_in _ _ r]
    omega

theorem routeOf_value (e : shape u a) (l : a.1.1.1.2 ≤ a.1.1.1.1)
    (b : Between a B) (t : j < rows u) (r : i < cols u) :
    routed (routeOf a) (Held.signed (rows u) B) j i =
      if j = a.1.1.1.2 then raySource a.1.1 (rootMap a) i else
      turned a.1.1 (rootMap a) j i := by
  rw [e.1] at t
  rw [e.2] at r
  simp only [routed,routeOf,mapped,tab_in _ _ t,tab_in _ _ r,
    tab_in _ _ (Nat.succ_lt_succ r),Nat.add_one_ne_zero,↓reduceIte,Nat.succ_sub_one]
  by_cases h : j = a.1.1.1.2
  · simp [h,Held.signed,e.1,b.1 _ r]
  · have v : j < a.1.1.1.2 := by omega
    simp only [h,↓reduceIte,tab_in _ _ (Nat.succ_lt_succ (v.trans_le l)),
      Nat.succ_sub_one,Nat.add_one_ne_zero, Nat.succ.injEq,turned,Held.signed,
      e.1,decide_eq_true (Nat.succ_lt_succ v)]
    split
    · rfl
    next w => exact b.2 j v i r w

end NR53.Alarm
