import NR15.Flag.ShuttleDown
import NR15.Split.Settled
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Lift

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby

open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Root.Carve NR15.Root.Slice
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n} {ρ : Fin n → Fin n}
  {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}
  {deck : Deck F} {E clocks : Mem ℕ} {m₁ : Chart.Marks F} {y : Bunch F}


variable {ν : ℤ}

section
variable (v : RunAt h (i+1) clocks task A w L O D J S book side j g deck E m₁)
  (x : Scheme I g.z g.shape g.owner (h.height i+1))
local notation "dest" => Insert.patched g (h.height i+1) x

variable (b : Launch h i task A w L O D J S book side j 0 (Insert.patched g (h.height i+1) x) c U tickets ρ)
include v

set_option maxHeartbeats 2100000 in
theorem balance_pack (val : Nested.account w L J S (O.due D) = ν) (a : Step n h i) (fr : Fresh h.P h.d clocks)
    (le : E (i+1) ≤ h.H*h.H/4) (s : b.Ice f) (y : b.Sun u) :
    Settled h i clocks task A w L J S (run (job h i n p r (bunch g book side deck E))) m₁ ν := by
  have r₀ := v.work.live
  have l := Insert.cold_order (cold:=f) x r₀.ready a.wide r₀.sorted b.plan b.data s.chart s.lit
  have z : NR15.Canopy.Sorted n u.chart :=
    Insert.hot_order x r₀.ready r₀.sorted b.plan b.data (by rw [← y.bits];exact y.shadow)
  have w₀ := s.working y l z a.sz
    (fun q => (v.work.usable a.valid fr q).patched_low a.valid (Stowed.ready r₀.ready) q x)
    a.hi (v.work.limit le) (prior v x a) v.work.safe
  have t₀ := tag v x
  have u₀ := s.tagged y t₀
  have m := s.masked y a.hi t₀.face (inner v x)
  rw [s.packed y (job h i n p r (bunch g book side deck E)) rfl rfl rfl rfl rfl (prepare x)]
  exact (RunAt.mk w₀ u₀ m).settled (by
    have he : b.parent.due b.writer = O.due D :=
      (congrArg (O.due D + ·) (first_free (F:=F) b.parent.base)).trans (add_zero _)
    rw [he]; exact val)


end

theorem balance_push
    (v : Settled h (i+1) clocks task A w L J S y m₁ ν)
    (a : Step n h i) (fr : Fresh h.P h.d clocks) (ex : S₀.Nonempty)
    (le : y.2.2 (i+1) ≤ h.H*h.H/4) :
    Ready (job h i n p r y).2.2.2 ∧
    Settled h i clocks task A w L J S (run (job h i n p r y)) m₁ ν := by
  obtain ⟨I,k₁,k₂,k,O,D,book,side,j,g,eq,v₀,val⟩ := v
  have ey : y = bunch g book side y.2.1 y.2.2 := Prod.ext eq rfl
  rw [ey]
  obtain ⟨x⟩ := scheme v₀ a.valid fr
  obtain ⟨c,U,tickets,ρ,b⟩ := launch v₀ x a fr
  obtain ⟨op,f,u,s,z⟩ := b.materialize a.hi a.ht a.limit ex
  exact ⟨ready x v₀.work.live.ready a.wide a.pos a.mono op,balance_pack v₀ x b val a fr le s z⟩

theorem balance_down (v : Settled h i clocks task A w L J S y m₁ ν)
    (a : ∀ l, l < i → Step n h l) (fr : Fresh h.P h.d clocks)
    (ex : S₀.Nonempty) (le : y.2.2 i ≤ h.H*h.H/4) (t : j ≤ i) :
    Prepared h i n p r y j ∧
    Settled h (i-j) clocks task A w L J S (down h i n p r y j) m₁ ν := by
  induction j with
  | zero => exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,v⟩
  | succ j ih =>
    obtain ⟨w₀,u₀⟩ := ih (by omega)
    have z : i-j = i-(j+1)+1 := by omega
    have e : (down h i n p r y j).2.2 (i-j) ≤ h.H*h.H/4 := by
      by_cases s : j = 0
      · subst j
        exact le
      rw [down_age s]
      exact Nat.zero_le _
    rw [z] at u₀ e
    obtain ⟨w₁,u₁⟩ := balance_push u₀ (a _ (by omega)) fr ex e
    refine ⟨?_,u₁⟩
    intro l d
    rcases (Nat.lt_succ_iff.mp d).eq_or_lt with rfl|o
    · exact w₁
    exact w₀ _ o

end NR15.Stairs.Lift

