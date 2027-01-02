import NR53.FrostPin
import NR53.FrostBucket

/-! A visit is either an actual change, a light member, or the representative itself. -/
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

theorem visit_cover (b : w.Conforms baseKey) (u : w.Outline baseKey top lit) :
    splitting w ⊆ visited w top := by
  intro i h
  have t := root_of_change h
  refine mem_filter.mpr ⟨mem_univ _,t,?_⟩
  by_cases l : flagsAt x n i.val = true
  · exact .inr (.inl l)
  have z := main_child t b u (j₀:=i) rfl l
  exact .inl (fun e => (mem_filter.mp h).2 (Fin.ext (e.symm.trans z)))

theorem visit_size (b : w.Conforms baseKey) (u : w.Outline baseKey top lit) :
    (visited w top).card ≤ (splitting w).card + (receding w).card + w.openingRoots.card := by
  have q : visited w top ⊆ splitting w ∪ receding w ∪ w.openingRoots := by
    intro i h
    obtain ⟨d,l⟩ := (mem_filter.mp h).2
    by_cases a : flagsAt x n i.val = true
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a⟩))
    rcases l with p|p|p
    · have e := main_child d b u (j₀:=i) rfl a
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
      exact fun y => p (e.trans (congrArg Fin.val y.symm))
    · contradiction
    exact mem_union_right _ (p.symm ▸ d)
  exact (card_le_card q).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))

end NR53.Front.Look.ScanEnv
