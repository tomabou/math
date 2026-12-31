import NR53.RackApplied
import NR53.RackCode

/-! The root of an opening group is active and its non-light members share the selected top child. -/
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

theorem root_open (a : i ∈ w.openingRoots) :
    w.opening (w.parts.ofAxis i) ∧ w.guide.stage.pin i = i ∧ w.guide.active i := by
  obtain ⟨u,v⟩ := (mem_filter.mp a).2
  exact ⟨u,v,v ▸ w.opening_active u⟩

theorem opening_part (a : i ∈ w.openingRoots) (j : Fin n) :
    w.parts.ofAxis j = w.parts.ofAxis i ↔ w.guide.stage.pin j = i := by
  rw [Subtype.ext_iff]
  change w.guide.stage.pin j = w.guide.stage.pin i ↔ _
  rw [(root_open a).2.1]

theorem main_child (a : i ∈ w.openingRoots) (b : w.Conforms baseKey)
    (u : w.Outline baseKey top lit) (h : w.guide.stage.pin j₀ = i)
    (v : flagsAt x n j₀.val ≠ true) : top i.val = (w.childHub j₀).val := by
  obtain ⟨o,z,t⟩ := root_open a
  obtain ⟨k,p,g,m⟩ := u.tallest i t o
  have d := (opening_part a j₀).mpr h
  have e : w.opening (w.parts.ofAxis j₀) := d.symm ▸ o
  have q := b.last j₀ k e (d.trans p.symm) (w.main_at e v) (m _ d)
  exact g.trans (congrArg Fin.val q.symm)

end NR53.Front.Look.ScanEnv
