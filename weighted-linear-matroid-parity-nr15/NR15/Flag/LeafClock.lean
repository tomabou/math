import NR15.Flag.LeafCash
import NR53.LadderVisitTotal
import NR53.VisitBudget
import NR53.RelayLength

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

open Front Branched.Rescan.Period
variable {N : ℕ} {y₀ : Cabinet F}
open Skew Skew.Hubs Phys.Bands
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {part : H → Wedge.FamilyOut F (Fin n)}

theorem Trace.activity_layer (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Layered n y₀) :
    starts ops true N ≤ 18 * rows (boot b₀).1 ∧ starts ops false N ≤ 18 * cols (boot b₀).1 := by
  have m := d.root.data
  obtain ⟨a,b⟩ := d.activity_layer o k
  have e (b) := t.starts_le v s m.length m.bound b
  constructor
  · have y : rows (boot b₀).1 = y₀.1.1.1.1.1.2+1 := s.1
    rw [y]
    exact (e true).trans ((Nat.add_le_add a le_rfl).trans (by simp))
  · have y : cols (boot b₀).1 = n := s.2.trans m.length
    rw [y];exact (e false).trans ((Nat.add_le_add b le_rfl).trans_eq (Nat.add_zero _))

theorem Trace.span_layer (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Layered n y₀) :
    Relay.span (boot b₀).1 ops N ≤ N + 144*area (boot b₀).1 := by
  obtain ⟨a,b⟩ := t.activity_layer v s d o
  have z := (initial b₀).small
  have l : width (boot b₀).1 true ≤ 2*(cols (boot b₀).1 + 2) := z true
  have r : width (boot b₀).1 false ≤ 2*(rows (boot b₀).1 + 2) := z false
  have h := v.edges_le.trans (Nat.mul_le_mul_left 2 a)
  have g := v.edges_le.trans (Nat.mul_le_mul_left 2 b)
  refine Nat.add_le_add le_rfl ((Nat.add_le_add (Nat.mul_le_mul h l) (Nat.mul_le_mul g r)).trans ?_)
  unfold area
  nlinarith

theorem Trace.invoice_layer (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Layered n y₀) :
    Relay.invoice c w (boot b₀).1 ops N ≤
      (c+1)*(N+144*area (boot b₀).1)*tariff (boot b₀).1 w :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (t.span_layer v s d o))


theorem Trace.listings_layer (t : Trace (boot b₀).1 ops ref y₀ 0 N k)
    (v : Valid b₀ ops board ref w N) (s : shape (boot b₀).1 (armed y₀))
    (d : Stacked R y₀ part) (o : Layered n y₀) (e : Performs p c) :
    Relay.listings p b₀ ops board N ≤ 144*area (boot b₀).1 :=
  Nat.le_of_add_le_add_left ((v.listings_le e).trans (t.span_layer v s d o))

end NR53.Alarm.Relay
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

open Branched.Rescan.Period

theorem Stacked.quota_layer (d : Stacked R x P) (o : Layered n x) (k : ℕ) :
    bankPairs n x k ≤ 38*(x.1.1.1.1.1.2+1)*(n+1) := by
  obtain ⟨a,b⟩ := d.issues_layer o k
  exact (Nat.add_le_add (Nat.mul_le_mul_right (n+1) a)
    (Nat.mul_le_mul_right (x.1.1.1.1.1.2+1) b)).trans (by nlinarith)

namespace Look
open Reserve Alarm
variable (w : Look R x P)
variable {ρ : Fin n → ℕ} {C cost : ℕ}
variable {prog : Code F (RankInput F) (Cursor F)}
include w

theorem visits_layer (o : Layered n x) {ds : List Alarm.Record}
    (s : w.Visits prog C ρ ds cost) :
    cost ≤ scanUnits n C (ds.length*(n+1)+(ds.map Prod.fst).sum+
      (582+2*logFactor n)*(x.1.1.1.1.1.2+1)*(n+1)) := by
  have r := w.state.quota_layer o ds.length
  have u := w.start_fund ρ
  refine (w.visits_budget s).trans (units_mono _ _ ?_)
  nlinarith

open Pilot
theorem side_layer (g : UnitScan F) (o : Layered n x) (M N k : ℕ) :
    sideFee g n x k ≤ scanUnits n (g.A+3*g.C) (eventBudget n x M N k) := by
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (units_room n _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (event_room n x M N k))
  rw [add_mul (k * _),← mul_assoc k,add_assoc]
  refine Nat.add_le_add le_rfl ?_
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (Nat.add_le_add_right (w.state.quota_layer o _) _).trans_eq (by ring)

end Look
end NR53.Front
