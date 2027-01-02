import NR53.ReedBounds
import NR53.NeedleIn
import NR53.AxleSample
import NR53.AxleFull

/-! Any nonzero coefficient on the new surface has a recorded address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

include y in
theorem Scanned.caught (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (z : Log.Listed roots w.openingRoots)
    (h : y.guide.coeff i ≠ 0) : hit (c.changesAt s roots) i.val := by
  unfold Guide.coeff at h
  split at h
  next a =>
    obtain ⟨f,b⟩ := a
    have n : y.res.row (w.afterHubs.ofAxis i) i ≠ 0 := fun v => h (by rw [v,zero_div])
    have t : y.guide.active i := by rw [Guide.active,ite_eq_left f];exact b
    by_contra v
    have u := (p.frozen y r z v).mpr t
    have l := (p.silent u (fun b => v ((changes_hit ..).mpr (.inl (.inl b))))).1
    obtain ⟨_,_,_,q⟩ := p.complete.1
    let U := (w.scan_closed c.ranked c.schedule y.res q).1
    obtain ⟨c₁,d₁,s₁⟩ := U.scale (U.living y.guide t) f
    have t : w.afterHubs.line d₀.M (w.afterHubs.ofAxis i) i ≠ 0 := by
      rw [s₁,Pi.smul_apply]
      exact mul_ne_zero d₁ n
    exact t (by simp [Skew.Hubs.line,Skew.slice,l _])
  exact (h rfl).elim

def shearAt (s : Reserve.Strand.Surface F) (k : ℕ) :=
  Reserve.Strand.scalar k (Reserve.Strand.inspect s k)

include y in
theorem Scanned.shear_eq (p : Scanned u s d₀ T t e j m l)
    (q : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β) (i : Fin n) :
    shearAt (c.surface s) i.val = y.guide.coeff i := by
  rw [shearAt,p.inspect_eq q r]
  exact (read_scalar w.next.root.lit i).trans (y.view.value i)

end NR53.Front.Look.ScanEnv
