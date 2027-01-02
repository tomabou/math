import NR15.Root.MdSplitStock
import NR15.Blank.Passage
import NR15.Tier.CxStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {h : Shelf F} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

def spanTime (μ : Replace.Packet F) (k : ℕ) :=
  (μ.2.1.2 k).2.2.2.1.toNat

def dueAt (μ : Replace.Packet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) (k : ℕ) :=
  if i ∈ Old.area n μ k ∧ w (Old.area n μ k) (χ (Old.pin n μ k))
    then spanTime μ k else 0

theorem total (μ : Replace.Packet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) : amount n μ χ w i = ∑ k ∈ range μ.1, dueAt μ χ w i k := rfl

theorem due_match (e : Weave.Match χ μ k ψ ν l)
    (t : spanTime μ k = spanTime ν l) :
    dueAt μ χ (charged N H b χ Z) i k = dueAt ν ψ (charged N H b ψ Z) i l :=
  if_congr (and_congr (by rw [e.area]) (charged_match e)) t rfl

theorem due_clip (p : k < μ.1) (s : m k = true) :
    dueAt (clip n μ m) χ w i (idx m k) = dueAt μ χ w i k := by
  unfold dueAt spanTime Old.pin
  rw [Tidy.zone_exact p s,Tidy.flag_exact p s]

theorem clipped (m : Mem Bool) (μ : Replace.Packet F) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) (i : Fin n) :
    amount n (clip n μ m) χ w i =
      ∑ k ∈ range μ.1, if m k then dueAt μ χ w i k else 0 := by
  suffices ∀ l ≤ μ.1, (∑ k ∈ range (idx m l), dueAt (clip n μ m) χ w i k) =
      ∑ k ∈ range l, if m k then dueAt μ χ w i k else 0 from this μ.1 le_rfl
  intro l
  induction l with
  | zero => intro; rfl
  | succ l ih =>
    intro u
    have t : l < μ.1 := u
    rw [sum_range_succ]
    by_cases y : m l = true
    · rw [rank_yes _ _ y,sum_range_succ,ite_eq_left y,ih t.le,due_clip t y]
    rw [rank_no _ _ y,ite_eq_right y,add_zero,ih t.le]

theorem divide (v : Lens.Ready z r c d I θ π τ Q A) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) :
    amount n z.tape (z.tone n) w i =
      amount n (z.activeTape r) (z.tone n) w i + amount n (z.coldTape r) (z.tone n) w i := by
  rw [show z.activeTape r = _ from v.agrees (z.kept r),
      show z.coldTape r = _ from v.agrees (z.rest r),total,clipped,clipped,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  simp only [kept, rest]
  by_cases g : z.dark (cover z r) k = true <;> simp [g]



def tax (N H : ℕ) (r₀ : Option ℕ) (χ : Fin n → Bool) : Set (Fin n) → Bool → Prop :=
  match r₀ with
  | .some x => charged N H x χ ∅
  | .none => fun _ _ => True

theorem taxed (e : Weave.Match χ μ k ψ ν l)
    (t : spanTime μ k = spanTime ν l) :
    dueAt μ χ (tax N H r₀ χ) i k = dueAt ν ψ (tax N H r₀ ψ) i l := by
  cases r₀ with
  | some => exact due_match e t
  | none =>
    simp only [dueAt,tax,and_true]
    rw [e.area,t]

theorem paid (u : Weave.Shadow χ μ ψ ν) (e : ∀ k < μ.1, spanTime μ k = spanTime ν k) :
    amount n μ χ (tax N H r₀ χ) i = amount n ν ψ (tax N H r₀ ψ) i := by
  rw [total,total,← u.1]
  exact sum_congr rfl (fun k a => taxed (u.2 k (mem_range.mp a)) (e k (mem_range.mp a)))

theorem charged_none : amount n μ χ (tax N H none χ) i = allowance μ i.val := by
  apply sum_congr rfl
  intro k _
  simp only [tax,and_true]
  exact if_congr Iff.rfl rfl rfl

theorem refreshed_time (a : Postorder.Job F) (u : k < a.count) :
    spanTime a.refreshed k = (a.flags k).2.2.2.1.toNat := by
  unfold spanTime
  change (a.newFlags k).2.2.2.1.toNat = _
  rw [Postorder.Job.newFlags,tab_in _ _ u]
  change (a.actions k).2.2.toNat = _
  rw [Postorder.Job.actions,tab_in _ _ u] <;> rfl

theorem shown_time {z' : Mid.Shelf F} {G G₁ : Grid F} {D₁ : Postorder.Split.Table} {p₁ : Mem ℕ}
    (e : Pivot.wheel z' G₁ D₁ p₁ = showcase n N H a b M z r h D p₀ G)
    (u : k < (z.activeTape r).1) :
    spanTime (z.activeTape r) k = spanTime z'.old k := by
  have w := congrArg (fun j : Pivot.Scroller F => j.1.old) e
  change z'.old = ((NR53.Repair.Actual.Middle.Veil.Release.renew n
      (z.activeTape r) (coating (z.dressAt r h) (fake n z)).fee).refreshed) at w
  rw [w,refreshed_time _ u] <;> rfl

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
