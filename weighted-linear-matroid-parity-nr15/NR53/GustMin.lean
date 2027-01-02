import NR53.GustTarget
import NR53.AxleWire
import NR53.LadderProbeExtra
import NR53.GustList

/-! An inserted direction uses its precise cut time from the edit queue and the scalar of the normalized read. -/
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

section
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {enoughLog₀ : Fin n → F} {N : ℕ}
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

theorem surface_size (h : c.chart = litData (hopBack x).1.1) (s : Pause F) :
    Reserve.Strand.lengthOf (c.surface s) = n ∧ rowsOf (c.surface s) = x.1.1.1.1.1.2 :=
  ⟨c.valid.length,by change c.chart.1.2 = _;rw [h];rfl⟩

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.tag_at (v : i ∈ extrasOf y d₀) :
    (shoot (c.surface s) (c.poolAt s) i.val).2.2.2 =
      Recall.tag y.guide d₀.L d₀.order i := by
  simp only [shoot,shot,Recall.tag,layout_added y v,(surface_size h s).1,p.first_time y enoughLog v]

theorem Scanned.test_at (j : Fin n) :
    Reserve.Strand.value (picture (c.surface s)) (shoot (c.surface s) (c.poolAt s) j.val) i.val =
      (w.afterData.B.mulVec (y.guide.vec j)) i := by
  rw [← w.probe_extra y i j c.β]
  simp only [Reserve.Strand.value,shoot,shot,p.inspect_eq h enoughLog,surface_chart,h]
  have eq : scalar j.val (pointAt (contact (hopBack x)) j.val) =
      factorAt (contact (hopBack x)) j.val := read_scalar w.next.root.lit j
  rw [eq]
  rfl

theorem Scanned.row_room (j : Fin n) (v : Extra y.guide d₀.L i j) :
    i.val < breadth (rowsOf (c.surface s)) (Reserve.Strand.lengthOf (c.surface s)) j.val := by
  have t := p.office_ok.writes.toCurrent
  have b := w.in_width y t i j c.β v
  dsimp only at b
  rw [Recall.width,ite_eq_left ((w.inserted_iff y t j c.β).mpr v.1)] at b
  rw [breadth,(surface_size h s).1,(surface_size h s).2]
  exact b

end

/-! One table entry after processing a single insertion has the precise minimum semantics. -/
section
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

section
variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)

include p y h enoughLog

theorem Scanned.step_min (k : Fin n) (a : k ∈ extrasOf y d₀)
    {A : Recall.Label → Prop} {b : Mem Recall.Label} (v : MinOf A (b i.val)) :
    MinOf (fun u => A u ∨ Extra y.guide d₀.L i k ∧ u = Recall.tag y.guide d₀.L d₀.order k)
      (Reserve.Strand.stage (c.surface s) (c.poolAt s) b k.val i.val) := by
  rw [Reserve.Strand.stage,widen_at]
  split
  · refine v.split ?_
    rw [Reserve.Strand.candidate,p.test_at y h enoughLog]
    split
    next l => exact .inl ⟨rfl,fun _ a => a.1.2 l⟩
    next l =>
      rw [p.tag_at y h enoughLog a]
      exact .inr ⟨⟨⟨(extra_iff y).mp a,l⟩,rfl⟩,Nat.succ_pos _,fun _ d => d.2.symm ▸ le_rfl⟩
  next e =>
    apply v.transfer
    exact fun _ => (or_iff_left fun d => e (p.row_room y h enoughLog k d.1)).symm

end

/-! Induction on the actual list of queued coordinates. No enumeration of the complement is needed. -/
section

theorem prefix_occurs (f : Mem ℕ) (k i : ℕ) :
    Reserve.occurs (k+1,f) i ↔ Reserve.occurs (k,f) i ∨ f k = i := by
  unfold Reserve.occurs
  exact Nat.exists_lt_succ_right

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.list_min (d : Ids)
    (valid : ∀ k, Reserve.occurs d k → ∃ j ∈ extrasOf y d₀, j.val = k) (i : Fin n) :
    MinOf (fun u => ∃ j, Reserve.occurs d j.val ∧ Extra y.guide d₀.L i j ∧
      u = Recall.tag y.guide d₀.L d₀.order j)
      (foldShots (c.surface s) (c.poolAt s) d i.val) := by
  obtain ⟨k,f⟩ := d
  induction k with
  | zero => exact .inl ⟨rfl,by simp [Reserve.occurs]⟩
  | succ k ih =>
    obtain ⟨b,q,d⟩ := valid (f k) ((prefix_occurs ..).mpr (.inr rfl))
    have a := ih (fun j v => valid j ((prefix_occurs ..).mpr (.inl v)))
    have z := p.step_min y h enoughLog b q (i:=i)
      (b:=foldShots (c.surface s) (c.poolAt s) (k,f)) a
    rw [d] at z
    apply z.transfer
    intro t
    constructor
    · rintro (⟨j,v,l⟩|l)
      · exact ⟨j,(prefix_occurs ..).mpr (.inl v),l⟩
      · exact ⟨b,(prefix_occurs ..).mpr (.inr d.symm),l⟩
    rintro ⟨j,v,l⟩
    rcases (prefix_occurs ..).mp v with g|g
    · exact .inl ⟨j,g,l⟩
    · exact .inr ((show j = b from Fin.ext (g.symm.trans d.symm)) ▸ l)

theorem Scanned.all_min (i : Fin n) :
    MinOf (Extras y.guide d₀.L d₀.order i)
      (foldShots (c.surface s) (c.poolAt s) (c.targets s) i.val) := by
  apply (p.list_min y h enoughLog _ (fun _ => (p.targets_at y enoughLog).mp) i).transfer
  intro u
  constructor
  · rintro ⟨j,_,a⟩
    exact ⟨j,a⟩
  rintro ⟨j,a,b⟩
  exact ⟨j,(p.targets_at y enoughLog).mpr ⟨j,(extra_iff y).mpr a.1,rfl⟩,a,b⟩

end

end

end NR53.Front.Look.ScanEnv
