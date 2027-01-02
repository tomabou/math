import NR15.Flag.StrokeRide

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open Phase Locations Graph
open Finset Matrix Skew Skew.Hubs Wedge Front Phys Phys.Uncut
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n : ℕ} {A : Mat F r p}
  {t : TreeData} {G : Locations r t.1 (count t+1)}
  {S S₀ : Selection r} {J : Selection p} {w : Mem Bool} {a : Mem ℤ}
  {M L N : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {e : Reprice.Task (Ordinary.Name p S₀) n}
  {s : S ⊆ S₀} {K : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {B : RankedGrid F}


open NR15.Flag.Decision (chosen lift)
open NR53.Branched.Restart
variable [Fintype H]


def job (r p : ℕ) (a : Mem ℤ) (t : TreeData) (w : Mem Bool) (key : Depot F) :
    Branched.Job F := (Forest.request r p a t w,key)

def after (z : Branched.Job F) (m : ℕ) : TreeData := (z.1.2.2.1.1,(plan z m).2.2)

structure Briefing (A : Mat F r p) (J : Selection p)
    (t : TreeData) (G : Locations r t.1 (Forest.count t+1))
    (f : Fin (Forest.count t+1) → ℕ) (a : Mem ℤ) (w : Mem Bool)
    (e : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (key : Depot F)
    (R : Hubs D H) (P : H → FamilyOut F (Fin n)) (M : ℕ) : Prop where
  positive : 0 < M
  active : sign S w
  valid : Feasible A (fun i => a i.val) (readTree r t) J S
  chart : ForSet r t S G
  limits : G.Maxima A (fun i => a i.val) (readTree r t) J S f
  mount : Mounted e s key R P
  check : First (ask e s key R P) (endCost A (fun i => a i.val) J S (readTree r t)) (2*M)

namespace Briefing
variable (y : Briefing A J t G f a w e s key R P M)
include y

theorem positions (d : ℕ) (l : d ≤ M) :
    (fun i : Fin (Forest.count t+1) => Branched.measure (job r p a t w key) d i.val) =
      G.width S (fun i => min d (f i)) :=
  measured y.chart y.active y.mount y.check y.valid y.limits (Nat.mul_le_mul_left 2 l)

theorem stop : ∃ k, Extreme G S f k ∧ chosen (job r p a t w key) M = min M (f k) :=
  choice y.chart y.active y.positions y.limits

theorem duration :
    0 < chosen (job r p a t w key) M ∧ chosen (job r p a t w key) M ≤ M :=
  interval y.chart y.active y.positions y.limits y.positive

theorem calculated : Decided (job r p a t w key) M :=
  reduce y.positions y.duration.2

theorem launch (u : Armed n K root key B) (pos : 0 < N) :
    Launched n K root (job r p a t w key) B N M := by
  refine ⟨y.mount.length,u.cued y.mount y.active pos,y.calculated,y.duration.2,?_⟩
  let m := plan (job r p a t w key) M
  exact (u.reprice y.mount y.active (b:=m.2.1)).actual (y.mount.adjust y.active) y.duration.1

theorem target :
    readTree r (after (job r p a t w key) M) =
      G.move (readTree r t) (G.width S (fun i => min (chosen (job r p a t w key) M) (f i))) :=
  next y.chart y.positions y.duration.2

theorem result :
    Feasible A (fun i => a i.val) (readTree r (after (job r p a t w key) M)) J S :=
  feasible y.chart y.positions y.limits y.valid y.duration.2

theorem added :
    charges S (readTree r t) (readTree r (after (job r p a t w key) M))
      (Stroke.uplift S (plan (job r p a t w key) M).2.1) (chosen (job r p a t w key) M) :=
  amounts y.chart y.positions y.duration.2

theorem portals :
    Portals R (clock (job r p a t w key) M) (refresh e R P (prepared (job r p a t w key) M))
      (dummyRow e) (mate e) :=
  y.mount.actual y.active y.check y.added (Nat.mul_le_mul_left 2 y.duration.2) y.result

end Briefing
end NR15.Flag.Stroke
