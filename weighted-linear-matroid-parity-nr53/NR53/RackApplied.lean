import NR53.RackShift
import NR53.FernMove
import NR53.BriarResult
import NR53.RackRoutes
import NR53.RackInit

/-! Simultaneous correctness of the stored labels and the directory under localized changes. -/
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
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}

structure Filed (f : Fin n → Fin n) (a : Filing) : Prop where
  sync : Grouped n a
  key : ∀ i : Fin n, a.1 i.val = (f i).val

theorem Filed.folders (a : Filed f a₃) : Folders f a₃.2.1 := by
  intro k
  refine ⟨(a.sync.ready k).exact,fun j => ?_⟩
  rw [a.sync.members]
  constructor
  · rintro ⟨e,v⟩
    exact ⟨⟨j,e⟩,rfl,(a.key ⟨j,e⟩).symm.trans v⟩
  rintro ⟨i,rfl,rfl⟩
  exact ⟨i.isLt,a.key i⟩

theorem Filed.change (a : Filed f a₃) (z : ListsAxes d A)
    (h : ∀ i ∈ A, f₂ i.val = (f₁ i).val) (u : ∀ i ∉ A, f i = f₁ i) :
    Filed f₁ (refile a₃ f₂ d.1) := by
  have g : ∀ j, Reserve.occurs d.1 j → j < n := by
    intro j p
    obtain ⟨i,_,rfl⟩ := (z.hit_iff _).mp p
    exact i.isLt
  refine ⟨a.sync.refiled f₂ g,fun i => ?_⟩
  change overWrite a₃.1 f₂ d.1 i.val = _
  rw [overWrite_read]
  split
  next e => exact h i ((z.has i).mp e)
  next e => exact (a.key i).trans (congrArg Fin.val (u i (mt (z.has i).mpr e)))

/-! From the current child groups to all groups of the next stage. -/
section

include y in
theorem Filed.merge (a : Filed w.childHub a₃)
    (h : RoutesFor w y b₃ tables) (z : ListsAxes d y.relabeled) :
    Filed y.guide.stage.pin (mergeFiles a₃ tables d.1) := by
  apply a.change z
  · intro i _
    have e : a₃.1 i.val = b₃ i.val := (a.key i).trans (h.source i).symm
    exact (congrArg (routeHub tables) e).trans (h.target i)
  intro i e
  exact by_contra fun z => e (mem_filter.mpr ⟨mem_univ _,z⟩)

end

end NR53.Front.Look.ScanEnv
