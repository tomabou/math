import NR53.InitLabPeriodInPort

/-! Read the boundary values for live posts and the completed pairs of all surviving singletons from the very same postorder scan. -/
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
variable {real : Mem ℕ} {y y₀ : Cabinet F}
namespace Bound

section

theorem head_key (b : Addr) (s₀ : Mem F)
    (size : x.width = n) (h : (x.cell i.val x.count).1 = j.val) :
    currentPin n (Branched.start (Restart.depot x b s₀) 0) i = j := by
  have e : x.heads i.val = j.val := by
    rw [File.heads,tab_in _ _ (i.isLt.trans_eq size.symm),
      File.line,tab_in _ _ (i.isLt.trans_eq size.symm),h]
  have q : (Branched.start (Restart.depot x b s₀) 0).1.1.1.1.2.1 i.val = j.val := e
  rw [currentPin,dite_eq_left (q.trans_lt j.isLt)]
  exact Fin.ext q

namespace InPort
variable (w : InPort x τ b root mask v X) (q : Face x root X E p P B) (s₀ : Mem F)
    (g : Tops x E root (origins x n) p x.count X.full B P f G)
include w q

theorem external (h : i ∉ X.zone) :
    currentPin n (Branched.start (Restart.depot (refreshed n x b.2.1) b s₀) 0) i =
      Recording.label τ i := by
  apply head_key (x:=refreshed n x b.2.1) _ _ w.size
  have r := ((w.dormant q).face q b.2.1).tape.kept.taped.span
  rw [zero_add,← w.count] at r
  rw [show (refreshed n x b.2.1).count = x.count from rfl,Refill.after r (Nat.zero_le _) h]
  exact (refresh_root w.entries w.current i).trans (congrArg Fin.val ((w.dormant q).outside h))

omit q in
theorem off (h : i ∉ X.zone) : Recording.label τ i ∉ X.zone := by
  rw [w.realm] at h ⊢
  exact mt pin_realm.mp h

include g

theorem dock :
    Surround (Branched.start (Restart.depot (refreshed n x b.2.1) b s₀) 0)
      (refreshed n x b.2.1) X f p := by
  have t := (w.dormant q).tops q w.count w.current w.entries g
  refine ⟨rfl,fun i h => head_key (x:=refreshed n x b.2.1) _ _ w.size (t.live h).head,?_,?_,?_,?_⟩
  · intro i h
    let a := refreshed n x b.2.1
    change a.fees i.val = _
    have e : i.val < a.width := i.isLt.trans_eq w.size.symm
    rw [File.fees,tab_in _ _ e,File.line,tab_in _ _ e]
    exact (t.live h).price
  · intro i h
    rw [w.external q s₀ h]
    exact w.off h
  · intro i h
    rw [w.external q s₀ h,w.external q s₀ (w.off h)]
    exact label_id τ i
  intro i h
  have e : i ∉ Restart.realm τ := w.realm ▸ h
  obtain ⟨a,y⟩ := Restart.external e
  refine ⟨Restart.Units τ a,Restart.gate τ a,?_⟩
  intro j eq
  change currentPin n _ j = currentPin n _ i at eq
  rw [w.external q s₀ h] at eq
  have off : j ∉ X.zone := by
    intro u
    rw [head_key b s₀ (x:=refreshed n x b.2.1) w.size (t.live u).head] at eq
    exact w.off h (eq ▸ (t.split.inside _ u).1)
  rw [w.external q s₀ off] at eq
  exact (Restart.gate_part _ _ _).mp (eq.trans ((Restart.gate_part _ _ _).mpr y))

end InPort

end

/-! The reentry program takes the physical postorder image with ranges, the surviving pair addresses, dimensions, mask and positive lengths. -/
section

abbrev Reentry (F : Type) := (((Refill.File F × Fast.Ranges) × Addr × Mem F) ×
  ((ℕ × ℕ) × ℕ × ℕ) × Mem Bool × Mem ℕ)

def incoming (x : Refill.File F) (v : Fast.Ranges) (b : Addr) (u : Mem F)
    (m d D t : ℕ) (mask : Mem Bool) (len : Mem ℕ) : Reentry F :=
  (((x,v),b,u),((m,d),D,t),mask,len)

namespace Reentry
variable (z₀ : Reentry F)

abbrev source := z₀.1.1.1
abbrev width := z₀.source.width
abbrev ranges := z₀.1.1.2
abbrev addr := z₀.1.2.1
abbrev flags := z₀.1.2.2
abbrev tags := z₀.2.1.1.1
abbrev bound := z₀.2.1.1.2
abbrev span := z₀.2.1.2.1
abbrev elapsed := z₀.2.1.2.2
abbrev hidden := z₀.2.2.1
abbrev lengths := z₀.2.2.2

def file := refreshed z₀.width z₀.source z₀.addr.2.1
def mapped := raw z₀.width z₀.file z₀.addr.2.1
def saved := binder z₀.file z₀.tags z₀.mapped z₀.addr z₀.ranges
def stock := deck z₀.width z₀.tags z₀.bound z₀.span z₀.elapsed z₀.file z₀.mapped z₀.addr
  z₀.ranges z₀.hidden
def depot := Restart.depot z₀.file z₀.addr z₀.flags
def restored := deposited z₀.width z₀.file z₀.hidden z₀.lengths (Branched.start z₀.depot 0)
def pins (n : ℕ) := fun i : Fin n => pointed z₀.restored i.val (z₀.stock.levels n i)
def startData := Repair.Actual.localInput z₀.file 0 0 0

end Reentry

end

/-! The mixed directory, histories and all renewed boundary conditions now use only the actual output of the postorder scan. -/
namespace InPort
variable (w : InPort x τ b root mask v X) (q : Face x root X E p P B)
    (g : Tops x E root (origins x n) p x.count X.full B P f G)

include w q

theorem saved (u₀ : Mem F) (d D t : ℕ) (len : Mem ℕ) :
    Slim.Fits (incoming x v b u₀ m d D t mask len).saved := by
  have h := (w.launch q).fits ((w.dormant q).face q b.2.1)
  change Slim.Fits (binder (refreshed x.width x b.2.1) m
    (raw x.width (refreshed x.width x b.2.1) b.2.1) b v)
  rw [w.size]
  exact h

include g

set_option maxHeartbeats 1150000 in
theorem returned (u₀ : Mem F) (d : ℕ)
    (times : ∀ i ∈ X.hidden, len i.val = len (root i).val)
    (bound : ∀ i ∈ X.hidden, 0 < len i.val)
    (s : Distance n D t x mask len)
    (sp : Spare n D t H x mask) (count : x.count ≤ 120*N) :
    let z₀ := incoming x v b u₀ m d D t mask len
    Stationed z₀.stock b (ticket τ) D d H t N (z₀.pins n) z₀.startData z₀.restored := by
  have a := w.dormant q
  have j := w.launch q
  have h := j.marking (a.face q b.2.1) a.stable
    (fun i m => by rw [a.same (X.hidden_subset m),times i m]) bound
  have e := j.resumed (a.face q b.2.1) (w.dock q u₀ g)
    (a.tops q w.count w.current w.entries g) h
    (a.distance q w.count w.current w.entries s)
    (a.spare q w.count w.current w.entries sp) (N:=N) count d
  intro z₀
  unfold Reentry.pins Reentry.startData Reentry.restored Reentry.depot Reentry.stock
    Reentry.mapped Reentry.file
  rw [show z₀.width = n from w.size]
  exact e

end InPort

end Bound

end NR53.Branched.Rescan.Period
