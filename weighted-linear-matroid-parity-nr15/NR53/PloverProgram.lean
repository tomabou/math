import NR53.PloverStart
import NR53.IbisUpdate

/-! Composition shares one execution of the handle reassignment with both parent-table writes. -/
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
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
variable (p : Scanned h.beginAt s d₀ T t e j m l)
  (hx : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β)
  (lim : roots.1 ≤ w.openingRoots.card)
  (file : Filed w.guide.stage.pin a₁)
  (file' : Filed y.guide.stage.pin a₂)
  (ed : ListsAxes f₀ (allEdits w y (c.changesAt s roots)))

abbrev MemoryJob (F : Type) := TagIn F × KeyRequest F × Mem ℕ × Mem ℕ × Mem ℕ

def afterTags (z : MemoryJob F) (a : TagTable) : ParentPatch F :=
  (z.2.1,z.2.2.1,a,z.2.2.2)

def updateMemory (z : MemoryJob F) : SavedState :=
  let a := shiftBy z.1
  (a,patchParents (afterTags z a))

def updateCode (a : Code F (TagIn F) TagTable)
    (b : Code F (ParentPatch F) (Mem ℕ × Mem ℕ)) : Code F (MemoryJob F) SavedState :=
  let p : Code F ((KeyRequest F × Mem ℕ × Mem ℕ × Mem ℕ) × TagTable) (ParentPatch F) :=
    .pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst))
      (.pair .snd (.seq .fst (.seq .snd .snd))))
  (.pair .snd (.seq .fst a) : Code F (MemoryJob F) _).seq (.pair .snd (p.seq b))

theorem updateCode_run (a : Code F (TagIn F) TagTable)
    (b : Code F (ParentPatch F) (Mem ℕ × Mem ℕ)) (z : MemoryJob F) :
    let p := a.run z.1
    let r := b.run (afterTags z p.1)
    (updateCode a b).run z = ((p.1,r.1),p.2+r.2) := by
  simp only [updateCode,afterTags,Code.run,zero_add]

theorem update_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (MemoryJob F) SavedState) (C K : ℕ), ∀ z,
      (p.run z).1 = updateMemory z ∧
      (p.run z).2 ≤ C*tagWork z.1 + K*patchWork z.2.1 := by
  obtain ⟨a,C,u⟩ := shift_tags_program F
  obtain ⟨b,K,v⟩ := patch_program F
  refine ⟨updateCode a b,C,K,fun z => ?_⟩
  rw [updateCode_run]
  dsimp only
  rw [(u z.1).1,(v _).1]
  exact ⟨rfl,Nat.add_le_add (u _).2 (v _).2⟩

end NR53.Front.Look.ScanEnv
