import NR53.InitLabPeriodMileage
import NR53.InitLabPeriodLeafOrigin
import NR53.InitLabPeriodStationed
import NR53.InitLabPeriodFreshPriority

/-! The same selected record supplies the archive handle, the leaf prices and the card bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
namespace Bound

section

def Remains (x : Refill.File F) (mask : Mem Bool) (H : ℕ)
    (j : Fin n) (L : Set (Fin n)) :=
  mask j.val ≠ true → ¬TwoAxes L → Footprint H x j L

namespace LedgerView

variable (a₀ : LedgerView x τ name b v root mask L)
include a₀

theorem has_room (sp : Spare n D t H x mask)
    (dep : ∀ i ∈ L, TrueDepth (x.pile n x.count i))
    (time : k < x.count) (sub : K ⊆ L) (pin : j ∈ K)
    (eq : x.pin n (k+1) j = j) (area : ∀ i, Selected x n k i ↔ i ∈ K)
    (real : ∀ i ∈ K, mask i.val ≠ true)
    (level : ∀ i ∈ K, marksAt n D t mask x i.val = (x.pile n (k+1) i).2.1)
    (pos : ∀ i ∈ K, 0 < marksAt n D t mask x i.val)
    (wide : ¬TwoAxes K) : Footprint H x j K := by
  refine sp _ time j K pin eq area real wide ?_
  rw [← level _ pin]
  exact selected_after a₀.spread.setup.width (dep j (sub pin)) (real j pin) (pos j pin)

theorem reserved (sp : Spare n D t H x mask)
    (dep : ∀ i ∈ L, TrueDepth (x.pile n x.count i)) (w : Marking x n mask len) :
    Matching x mask (marksAt n D t mask x) L (Remains x mask H) := by
  refine ⟨fun _ _ _ two _ _ f => (f two).elim,?_,?_⟩

  · intro j K _ wide hidden key f
    refine (wide ⟨j,j,?_⟩).elim
    intro i m
    have y := hidden _ m
    rw [w.uniform,key _ m] at y
    exact (f y).elim
  intro k time j K sub pin eq area real level pos _
  exact a₀.has_room sp dep time sub pin eq area real level pos

theorem matched (sp : Spare n D t H x mask)
    (dep : ∀ i ∈ L, TrueDepth (x.pile n x.count i))
    (fees : ∀ i ∈ L, mask i.val ≠ true → π i = x.table.2 i.val)
    (d : ℕ) (len : Mem ℕ) :
    Matching x mask (marksAt n D t mask x) L
      (Stops (deck n m d D t x name b v mask) (ticket τ) (Hubs.side (small n x.rows))
        (tones n x.rows) π H (shows x n mask len)) := by
  have width : x.width = n := a₀.spread.setup.width
  refine ⟨fun _ _ _ small real => .pair small real,?_,?_⟩
  · intro j K _ wide hidden key
    refine .hidden wide hidden (fun i m => marked_one width (hidden _ m)) ?_
    intro i m
    rw [shows,adjusted,anchor,ite_eq_left (hidden _ m),key i m]
    exact anchored_bottom _ _ _ _ _
  intro k time j K sub pin eq area real level pos
  by_cases h : TwoAxes K
  · exact .pair h real
  refine .kept h real (row_bill (a₀.has_room sp dep time sub pin eq area real level pos h)) ?_

  have same (i) (w : i ∈ K) : shows x n mask len i = x.pile n x.count i := by
    rw [shows,adjusted,anchor,ite_eq_right (real _ w)]
  obtain ⟨p,Y,u⟩ := a₀.spread.archive a₀.fits
    (a₀.record k time j K sub pin eq area real) time
    (a₀.visible _ (sub pin) (real _ pin)) h level pos same
    (fun _ w => fees _ (sub w) (real _ w)) mask d
  exact ⟨p,_,Y,u⟩

end LedgerView

end

/-! All input hypotheses for another postorder state refer to the same file, assignment and compressed cache. -/
section

structure Launchpad (x : Refill.File F) (τ : Reprice.Task (Ordinary.Name m S) n)
    (b : Addr) (real : Mem ℕ) (root : Fin n → Fin n)
    (mask : Mem Bool) (v : Fast.Ranges) (X : Upper (Fin n)) : Prop where
  size : x.width = n
  rows : x.rows ≤ n
  space : n ≤ 4*(massOf (small n x.rows)+m+1)
  room : m ≤ n
  keys : Names (layout τ) b
  entries : ∀ i : Fin n, real i.val = (Recording.label τ i).val
  current : ∀ i : Fin n, x.root i.val = (root i).val
  agree : ∀ i, root i = root (Recording.label τ i)
  visible : ∀ i ∈ X.zone, i ∉ X.hidden → Recording.label τ (root i) = Recording.label τ i
  active : ∀ i ∈ X.zone, ∃ k, ticket τ i k
  priority : Restitch.Priority x n
  marks : ∀ i : Fin n, mask i.val = true ↔ i ∈ X.hidden
  large : ∀ i ∈ X.hidden, ¬TwoAxes {k | root k = root i}
  fresh : Fast.Good x v
  nested : Slim.Nested x
  labels : Refill.Labels root root X
  count : x.count = X.nodes

def origins (x : Refill.File F) (n : ℕ) (i : Fin n) := x.table.2 i.val

structure Face (x : Refill.File F) (root : Fin n → Fin n) (X : Upper (Fin n))
    (E : Matrix (Fin n) (Fin n) F) (p : Fin n → ℤ)
    (P : FamilyOut F (Fin n)) (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  tape : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) true 0 X root
    (origins x n) p (tones n x.rows) P B
  leaves : X.FitsLeaves (origins x n) (tones n x.rows)
  fits : FitsInside X.full B E

namespace Launchpad

variable {real : Mem ℕ} (w : Launchpad x τ b real root mask v X)
include w

theorem spread : Spread x (raw n x real) τ b root :=
  ⟨w.keys,raw_at w.current w.entries,w.current,w.agree,w.priority,
   setup_pairs w.size w.rows w.space w.room w.keys (raw_at w.current w.entries) w.priority⟩

theorem fits (q : Face x root X E p P B) :
    Slim.Fits (binder x m (raw n x real) b v) :=
  Bound.fits q.tape.kept w.labels w.spread.labels (restore w.agree (label_id τ))
    w.size w.count w.fresh w.nested (w.rows.trans_eq w.size.symm) (w.room.trans_eq w.size.symm) _

theorem ledger (q : Face x root X E p P B) :
    LedgerView x τ (raw n x real) b v root mask X.zone := by
  refine ⟨w.spread,w.fits q,fun i h u => w.visible i h (mt (w.marks i).mpr u),?_⟩

  intro k time j K sub pin eq area h
  have e : Disjoint K X.hidden := Set.disjoint_left.mpr (fun i u g => h i u ((w.marks i).mpr g))
  have r := record_upper q.tape w.labels q.leaves (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i l;omega) q.fits (Nat.zero_le _) (by rwa [zero_add,← w.count]) area e
  exact w.spread.certify r (fun _ u => w.active _ (sub u))
    (fun _ u => w.visible _ (sub u) (Set.disjoint_left.mp e u)) time pin eq

theorem status (q : Face x root X E p P B) : StatusAt x x.count X.full := by
  rw [w.count,← Nat.zero_add X.nodes]
  exact w.spread.status q.tape w.labels q.leaves (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i l;omega) q.fits w.active w.visible

theorem coded (q : Face x root X E p P B) : Coded x mask x.count X.full := by
  rw [w.count,← Nat.zero_add X.nodes]
  exact coded_upper q.tape w.current w.labels q.leaves (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i l;omega) q.fits (fun i _ => w.marks i) w.large

end Launchpad

end

end Bound

end NR53.Branched.Rescan.Period
