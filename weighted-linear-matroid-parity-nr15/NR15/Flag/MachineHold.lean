import NR15.Flag.SeasonAccount
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Machine
variable {X Y : State F} {ρ : Table F}
def active (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ)
    (p : Size) (d : Market.Desk F) (X : State F) :=
  ∃ u : Archive ok pos c p d, u.out = X

def values (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ)
    (p : Size) (d : Market.Desk F) (X : State F) :=
  (range (Parameters.capital c p+1)).filter fun n =>
    ∃ u : Archive ok pos c p d, u.out = X ∧ u.asset = n

theorem listed (u : Archive ok pos c p d) (h : u.out = X) :
    u.asset ∈ values ok pos c p d X :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u.limited),u,h,rfl⟩

def largest (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ)
    (p : Size) (d : Market.Desk F) (X : State F) := (values ok pos c p d X).sup id

variable (h : active ok pos c p d X)
include h in
theorem exists_best : ∃ u : Archive ok pos c p d, u.out = X ∧
    u.asset = largest ok pos c p d X := by
  obtain ⟨u,m⟩ := h
  obtain ⟨n,f,g⟩ := Finset.exists_max_image (values ok pos c p d X) id ⟨_,listed u m⟩
  obtain ⟨v,x,rfl⟩ := (mem_filter.mp f).2
  exact ⟨v,x,(Finset.le_sup (f:=id) f).antisymm (Finset.sup_le g)⟩

def best (h : active ok pos c p d X) : Archive ok pos c p d := (exists_best h).choose
theorem view (h : active ok pos c p d X) : (best h).out = X := (exists_best h).choose_spec.1
theorem fixed (h : active ok pos c p d X) : (best h).asset = largest ok pos c p d X :=
  (exists_best h).choose_spec.2

def credit (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ)
    (p : Size) (d : Market.Desk F) (X : State F) :=
  Parameters.equity δ c p (largest ok pos c p d X)

theorem ceiling (u : Archive ok pos c p d) :
    credit ok pos c p d u.out ≤ Parameters.equity δ c p u.asset := by
  have t : u.asset ≤ largest ok pos c p d u.out := Finset.le_sup (f:=id) (listed u rfl)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left t _))) (Parameters.nonneg ..)

def fallback (F : Type) [Field F] [DecidableEq F] : State F :=
  ((0,0,0),blank F,Flock.clear,0)

def start (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ)
    (p : Size) (d : Market.Desk F) (K : Grid F) :=
  if v : Point c p d K then (Archive.obtain_new ok pos v).choose.out else fallback F

theorem opened (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (v : Point c p d K) :
    ∃ u : Archive ok pos c p d, u.newly K ∧ u.out = start ok pos c p d K := by
  unfold Machine.start
  rw [dite_eq_left v]
  exact ⟨_,(Archive.obtain_new ok pos v).choose_spec,rfl⟩

def permit (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ) (p : Size)
    (a : Change d e) (K K' : Grid F) (X : State F) :=
  Point c p d K ∧ Point c p e K' ∧ a.Valid ∧ active ok pos c p d X

namespace permit
variable (v : permit ok pos c p a K K' X)
def old := best v.2.2.2
def prune : Prune v.old a K' := Classical.choice (Prune.obtain_prune _ v.2.2.1 v.2.1)
theorem wages : 1 ≤ Parameters.expense c p + v.old.cost a :=
  (Parameters.positive v.1.toSized).trans (le_add_of_nonneg_right
    (zero_le_one.trans (v.old.D.one _ _)))
end permit
end Machine
end NR15.Flag.Aux.Epoch

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Machine
variable {X Y : State F} {ρ : Table F}
abbrev Probe (d : Market.Desk F) := ℕ → Fin d.n → F
abbrev Box (d : Market.Desk F) := Table F × Probe d × ℝ

def before (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ) (p : Size)
    (a : Change d e) (K K' : Grid F) (X : State F) : Box d :=
  if v : permit ok pos c p a K K' X then
    (v.prune.table,v.prune.probes,Parameters.expense c p + v.old.cost a)
  else (vacant F,0,1)

def after (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ) (c : ℕ) (p : Size)
    (a : Change d e) (K K' : Grid F) (X : State F) (ρ : Table F) : State F × ℝ :=
  if v : permit ok pos c p a K K' X then
    if h : Shifted a v.prune.probes v.prune.table ρ then
      let w := (v.prune.obtain_added ρ h).choose
      (w.out,Parameters.expense c p + v.old.cost a + Prune.price (u:=v.old) (a:=a) w)
    else (fallback F,1)
  else (fallback F,1)

namespace permit
variable (v : permit ok pos c p a K K' X)
theorem first :
    before ok pos c p a K K' X = (v.prune.table,v.prune.probes,Parameters.expense c p + v.old.cost a) :=
  dite_eq_left v

theorem prior :
    credit ok pos c p d X = Parameters.equity δ c p v.old.asset := by
  unfold Machine.credit permit.old
  rw [fixed]

def fresh (_v : permit ok pos c p a K K' X) (ρ : Table F) :=
  Shifted a (before ok pos c p a K K' X).2.1 (before ok pos c p a K K' X).1 ρ

theorem second (h : v.fresh ρ) :
    ∃ w : Archive ok pos c p e, v.prune.added ρ w ∧
      after ok pos c p a K K' X ρ = (w.out,Parameters.expense c p + v.old.cost a +
        Prune.price (u:=v.old) (a:=a) w) := by
  unfold fresh at h
  rw [v.first] at h
  unfold Machine.after
  rw [dite_eq_left v,dite_eq_left h]
  exact ⟨_,(v.prune.obtain_added ρ h).choose_spec,rfl⟩

theorem correct (m : Parameters.Cover δ c k) (h : v.fresh ρ) :
    1 ≤ (after ok pos c p a K K' X ρ).2 ∧
    active ok pos c p e (after ok pos c p a K K' X ρ).1 ∧
    (before ok pos c p a K K' X).2.2 + (after ok pos c p a K K' X ρ).2 +
      credit ok pos c p e (after ok pos c p a K K' X ρ).1 ≤
      credit ok pos c p d X + charge δ k p a := by
  obtain ⟨w,u,t⟩ := v.second h
  rw [t,v.first,v.prior]
  refine ⟨v.wages.trans (le_add_of_nonneg_right (zero_le_one.trans (w.D.one _ _))),
    ⟨w,rfl⟩,?_⟩
  exact (add_le_add (le_refl _) (ceiling w)).trans
    (Parameters.next v.1.toSized m a w.limited u.2.2.1)

end permit
end Machine
end NR15.Flag.Aux.Epoch
