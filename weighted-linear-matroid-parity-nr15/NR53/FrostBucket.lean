import NR53.FrostRoot
import NR53.FrostFront

/-! Description and uniqueness of each selected group, even when the light list is empty. -/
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

def neededAt (_w : Look R x P) (top : Mem ℕ) (i j : Fin n) :=
  top i.val ≠ i.val ∨ flagsAt x n j.val = true ∨ j = i

def visited (w : Look R x P) (top : Mem ℕ) :=
  univ.filter fun j => w.guide.stage.pin j ∈ w.openingRoots ∧
    neededAt w top (w.guide.stage.pin j) j

theorem at_bucket (z : i ∈ w.openingRoots) (a : Folders w.guide.stage.pin D₀)
    (u : w.Outline baseKey top lit) :
    let q := bucketFor D₀ top lit i.val
    Reserve.Exact q ∧ ∀ k, hit q k ↔ ∃ j : Fin n,
      j.val = k ∧ w.guide.stage.pin j = i ∧ neededAt w top i j := by
  obtain ⟨o,h,t⟩ := root_open z
  dsimp only [bucketFor]
  split
  next e =>
    refine ⟨(u.exacts i).enter _,fun k => ?_⟩
    rw [(u.exacts i).enter_hit,u.lights i t o]
    constructor
    · rintro (⟨j,rfl,y,f⟩ | rfl)
      · exact ⟨j,rfl,(opening_part z j).mp y,.inr (.inl f)⟩
      exact ⟨_,rfl,h,.inr (.inr rfl)⟩
    rintro ⟨j,rfl,l,p|p|p⟩
    · exact (p e).elim
    · exact .inl ⟨j,rfl,(opening_part z j).mpr l,p⟩
    exact .inr (congrArg Fin.val p)
  next e =>
    refine ⟨(a i.val).1.enter _,fun k => ?_⟩
    rw [(a i.val).1.enter_hit,(a i.val).2]
    constructor
    · rintro (⟨j,rfl,y⟩ | rfl)
      · exact ⟨j,rfl,Fin.ext y,.inl e⟩
      exact ⟨_,rfl,h,.inl e⟩
    rintro ⟨j,rfl,l,_⟩
    exact .inl ⟨j,rfl,congrArg Fin.val l⟩

/-! A length-tight input list is injective and contains no out-of-range key. -/
theorem simple_listed (b : Log.Listed roots A) (h : roots.1 ≤ A.card) : Bundle.Simple roots := by
  have u : axes A ⊆ Log.Renew.ids roots := by
    intro i a
    obtain ⟨j,q,rfl⟩ := mem_image.mp a
    exact Cue.occurs_iff.mp ((b j).mp q)
  have y := card_le_card u
  rw [axes,card_image_of_injective _ Fin.val_injective,Log.Renew.ids] at y
  have e : #(Finset.image roots.2 (range roots.1)) = #(range roots.1) :=
    le_antisymm card_image_le ((card_range _).le.trans (h.trans y))
  have g := card_image_iff.mp e
  exact fun i b j l r => g (mem_range.mpr b) (mem_range.mpr l) r

theorem listed_root (a : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (q : Reserve.occurs roots k) : ∃ i ∈ w.openingRoots, i.val = k := by
  let i : Fin n := ⟨k,roots_small a b q⟩
  exact ⟨i,(a i).mpr q,rfl⟩

end NR53.Front.Look.ScanEnv
