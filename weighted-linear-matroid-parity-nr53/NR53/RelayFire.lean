import NR53.AlarmMapped
import NR53.Stacked

/-! After a jump the clock price agrees with the next cabinet, including the source and all simultaneously reopened parts. The next rate is chosen separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}
open Front
variable {y₀ : Cabinet F} {Y : Finset ℕ} {M : Finset (Fin n)} {A : Fin n → Prop}
variable {N : ℕ}
variable {S : Status} {board₀ : Grid F}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P₀ : H → FamilyOut F (Fin n)}

def fire (a : Front.Drive F) (z : MapData F) : Order :=
  ((2,false,0,0),0,leastTime a.2.2.1 a.1.1.1.1 (Front.due a z),mapped a.1.1 z)
abbrev launch (a : Front.Drive F) := fire a (rootMap a)

def Waiting (u : Plan) (S : Status) (a : Front.Drive F) :=
  shape u a ∧ Same u S.1 (frontPrice a) ∧ a.2.2.1 ≤ S.2.2

theorem launch_test (w : Look R y₀ P₀) (e : Waiting u S (armed y₀))
    (z : Same u S.2.1 (frontSpeed (armed y₀))) (b : Between (armed y₀) board₀) :
    Pilot.Test u S (launch (armed y₀)) (armed y₀) (n+1) (Held.signed (rows u) board₀) := by
  have r : OnRoot R (armed y₀) := ⟨w.state.root.data,w.state.root.pair,
    w.state.root.base,w.state.root.same⟩
  exact ⟨e.1,e.2.1,z,rfl,(deadline_le _).trans e.2.2,common_front r e.1,w.pos,
    routeOf_valid r e.1 b⟩

theorem flow_next (w : Look R y₀ P₀) (s : shape u (armed y₀)) :
    Same u (flow (frontPrice (armed y₀)) (frontSpeed (armed y₀)) (elapsed y₀))
      (frontPrice (armed (hopBack y₀))) := by
  intro b i l
  let a := armed y₀
  change move (frontPrice a b i) (frontSpeed a b i) (elapsed y₀) =
    if b = true ∧ i = a.1.1.1.2 then a.2.1 - (elapsed y₀:ℤ) else
      newPrice a (rootMap a) (elapsed y₀) i
  by_cases t : b = true ∧ i = a.1.1.1.2
  · simp [move,frontPrice,frontSpeed,t,sub_eq_add_neg]
  have g : i < a.1.1.1.1 := by
    cases b
    · exact l.trans_eq s.2
    · have f : i < a.1.1.1.2 + 1 := l.trans_eq s.1
      have : i ≠ a.1.1.1.2 := fun r => t ⟨rfl,r⟩
      have h : a.1.1.1.2 ≤ a.1.1.1.1 :=
        w.state.root.data.bound.trans_eq w.state.root.data.length.symm
      omega
  rw [move,frontPrice,frontSpeed,ite_eq_right t,ite_eq_right t,ite_eq_right t,
    newPrice,tab_in _ _ g]

theorem launch_next (w : Look R y₀ P₀) (e : Waiting u S (armed y₀)) :
    Waiting u (after S (launch (armed y₀)) (armed y₀)) (armed (hopBack y₀)) :=
  ⟨e.1,flow_next w e.1,Nat.sub_le_sub_right e.2.2 _⟩

end NR53.Alarm.Relay
