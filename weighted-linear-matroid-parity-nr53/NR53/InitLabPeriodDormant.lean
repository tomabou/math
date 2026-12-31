import NR53.InitLabPeriodLaunchpad
import NR53.RestartNames

/-! Complete the dormant gate fibres by their ordinary pair labels. All active row and coefficient data are unchanged. -/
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

def refreshed (n : ℕ) (x : Refill.File F) (real : Mem ℕ) :=
  rekey x (tab 0 n (fun i => x.root (real i)))

def completed (root : Fin n → Fin n) (τ : Reprice.Task (Ordinary.Name m S) n) :=
  root ∘ Recording.label τ

theorem refresh_root (realRead : ∀ i, real i.val = (Recording.label τ i).val)
    (key : ∀ i : Fin n, x.root i.val = (root i).val) (i : Fin n) :
    (refreshed n x real).root i.val = (completed root τ i).val := by
  change tab 0 n (fun k => x.root (real k)) i.val = _
  rw [tab_in _ _ i.isLt,realRead,key];rfl

theorem pin_realm : Recording.label τ i ∈ Restart.realm τ ↔ i ∈ Restart.realm τ := by
  refine ⟨?_,Restart.root_in⟩
  intro h
  by_contra p
  obtain ⟨a,rfl|rfl⟩ := Restart.external p
  · rw [Restart.unit_label] at h
    exact Restart.gate_out _ _ h
  rw [Restart.gate_label] at h
  exact Restart.gate_out _ _ h

structure Dormant (τ : Reprice.Task (Ordinary.Name m S) n) (root : Fin n → Fin n)
    (X : Upper (Fin n)) : Prop where
  realm : X.zone = Restart.realm τ
  scope : ∀ i ∉ X.zone, root i = i
  fixed : ∀ i, root (root i) = root i
  paired : ∀ i ∈ X.zone, root i = root (Recording.label τ i)
  sealed : Restitch.saturated root X.zone

theorem Face.dormant (q : Face x root X E p P B)
    (l : Refill.Labels root root X)
    (realm : X.zone = Restart.realm τ) (scope : ∀ i ∉ X.zone, root i = i)
    (fixed : ∀ i, root (root i) = root i)
    (paired : ∀ i ∈ X.zone, root i = root (Recording.label τ i)) :
    Dormant τ root X :=
  ⟨realm,scope,fixed,paired,(linked_upper q.tape.kept l).1⟩

namespace Dormant
variable (a₀ : Dormant τ root X)
include a₀

theorem same (h : i ∈ X.zone) : completed root τ i = root i := (a₀.paired _ h).symm

theorem outside (h : i ∉ X.zone) : completed root τ i = Recording.label τ i := by
  refine a₀.scope _ (fun u => h ?_)
  rw [a₀.realm] at u ⊢
  exact pin_realm.mp u

theorem inside (h : i ∈ X.zone) : root i ∈ X.zone := a₀.sealed _ h _ (a₀.fixed i)

theorem same_fibre (h : i ∈ X.zone) (k : Fin n) :
    completed root τ k = root i ↔ root k = root i := by
  constructor
  · intro t
    have e := a₀.sealed _ h (Recording.label τ k) t
    rw [a₀.realm] at e
    exact (a₀.paired _ (a₀.realm.symm ▸ pin_realm.mp e)).trans t
  exact fun t => (a₀.same (a₀.sealed _ h k t)).trans t

theorem stable (i : Fin n) :
    completed root τ (completed root τ i) = completed root τ i := by
  by_cases y : i ∈ X.zone
  · rw [a₀.same y,a₀.same (a₀.inside y),a₀.fixed]
  rw [a₀.outside y]
  exact (congrArg root (label_id τ i)).trans (a₀.outside y)

theorem agree (i : Fin n) : completed root τ i = completed root τ (Recording.label τ i) :=
  congrArg root (label_id τ i).symm

end Dormant

end Bound

end NR53.Branched.Rescan.Period
