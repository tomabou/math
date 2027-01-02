import NR53.DawnLive
import NR53.DawnPair

/-! Moving labels simultaneously moves both color-specific lists. -/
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
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}

structure BySide (m : ℕ) (f : Fin n → Fin n) (a : Filing) : Prop where
  sync : Grouped n a
  label : ∀ i : Fin n, a.1 i.val = sideSlot (f i).val (decide (i.val < m))

theorem BySide.move (b : BySide m f a₃) (q : Filed f₁ a₄)
    (l : ListsAxes d A) (t : ∀ i ∉ A, f i = f₁ i) :
    BySide m f₁ (reindexSides m a₄.1 a₃ d.1) := by
  have v : ∀ j, Reserve.occurs d.1 j → j < n := by
    intro j u
    obtain ⟨i,_,rfl⟩ := (l.hit_iff _).mp u
    exact i.isLt
  refine ⟨b.sync.refiled _ v,fun i => ?_⟩
  change overWrite a₃.1 (sideKey m a₄.1) d.1 i.val = _
  rw [overWrite_read]
  split
  · rw [sideKey,q.key]
  next e => rw [b.label,t i (mt (l.has _).mpr e)]

theorem BySide.sheet (b : BySide x.1.1.1.1.1.2 f a₃) (s : Bool) (k j : ℕ) :
    hit (a₃.2.1 (sideSlot k s)) j ↔
      ∃ i : Fin n, i.val = j ∧ (f i).val = k ∧ w.dye i = s := by
  have h (i : Fin n) : w.dye i = decide (i.val < x.1.1.1.1.1.2) := by simp [dye,Skew.Hubs.side,small]
  rw [b.sync.members]
  constructor
  · rintro ⟨e,q⟩
    let i : Fin n := ⟨j,e⟩
    obtain ⟨r,p⟩ := (slot_iff ..).mp ((b.label i).symm.trans q)
    exact ⟨i,rfl,r,(h i).trans p⟩
  rintro ⟨i,rfl,r,t⟩
  exact ⟨i.isLt,(b.label i).trans ((slot_iff ..).mpr ⟨r,(h i).symm.trans t⟩)⟩

end NR53.Front.Look.ScanEnv
