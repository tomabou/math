import NR53.RelayBooked
import NR53.RelayTrace

/-! P.24. The length of the actual lists, including zero entries and orientation duplicates, is bounded independently of the number of quotes and unchanged target updates. -/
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

def printed (q : Order) (y : State) := if tag q = 2 then y.2.2.2.1 else 0
def listings (p : Scan F) (b : Initial) (ops : Mem Order) (board : Mem (Held.Frame F)) (n : ℕ) :=
  ∑ j ∈ Finset.range n, printed (ops j) (record p b ops board (j+1))

theorem Effect.printed_le (e : Effect x d q a y d') (s : Sized x.1) :
    printed q y + load x.1 d' ≤ load x.1 d + border x.1 q := by
  by_cases l : tag q = 2
  · rw [printed,ite_eq_left l]
    exact (e.jump l).2.2.2.trans (Nat.le_add_right _ _)
  rw [printed,ite_eq_right l,zero_add]
  simp only [Effect,l,↓reduceIte] at e
  split_ifs at e
  · rw [e.2]; exact Nat.le_add_right _ _
  · rw [e.2];exact change_load s (by assumption)
  · rw [e.2.1]; exact Nat.le_add_right _ _

theorem Valid.balance (v : Valid b₀ ops board ref w n) (e : Performs p c) (l : i ≤ n) :
    ∃ d, Agree (record p b₀ ops board i).1 d ∧ view d = model b₀ ops ref i ∧
      listings p b₀ ops board i + load (boot b₀).1 d ≤
        ∑ j ∈ Finset.range i, border (boot b₀).1 (ops j) := by
  induction i with
  | zero =>
    exact ⟨fresh b₀,initial b₀,rfl,by simp [listings]; exact empty_load b₀⟩
  | succ i ih =>
    obtain ⟨d,s,t,g⟩ := ih (Nat.le_of_succ_le l)
    obtain ⟨d',h,y,_⟩ := correct e s ((v i l).real record_plan t)
    have a := y.printed_le s.size
    rw [record_plan] at a
    refine ⟨d',by rw [record_step];exact h,by rw [y.after,t];rfl,?_⟩
    rw [listings,sum_range_succ,sum_range_succ,record_step]
    unfold listings at g
    omega

theorem Valid.listings_le (v : Valid b₀ ops board ref w n) (e : Performs p c) :
    n + listings p b₀ ops board n ≤ Relay.span (boot b₀).1 ops n := by
  obtain ⟨d,_,_,j⟩ := v.balance e le_rfl
  simp only [split_border,sum_add_distrib,← sum_mul] at j
  exact Nat.add_le_add le_rfl ((Nat.le_add_right _ _).trans j)

open Front Skew Skew.Hubs Phys.Bands
variable {y₀ : Cabinet F} {N : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {part : H → Wedge.FamilyOut F (Fin n)}

theorem Trace.listings (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Ordered n y₀) (e : Performs p c) :
    Relay.listings p b₀ ops board N ≤ 144*area (boot b₀).1 :=
  Nat.le_of_add_le_add_left ((v.listings_le e).trans (t.span v s d o))

end NR53.Alarm.Relay
