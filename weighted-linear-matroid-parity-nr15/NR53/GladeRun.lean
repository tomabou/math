import NR53.GroveFinish
import NR53.GrovePrice

/-! Linking all three programs without any intervening lookup or witness. -/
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
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}

abbrev Hits (F : Type) := SurfaceOut F × Reserve.Strand.Routes
abbrev FinalStep (F : Type) := Middle F × Hits F

def sending (z : FinalStep F) : Ending :=
  let a := z.1.1
  let v := z.2.1.1
  ((a.1.1.1.1.1.2,a.2.2),z.1.2,(v.1.1.2.1,v.2.1),z.2.2)

def carriage (F : Type) : Code F (FinalStep F) Ending :=
  let a : Code F (FinalStep F) (StartParts F) := .seq .fst .fst
  let v : Code F (FinalStep F) (RecordOut F) := .seq .snd (.seq .fst .fst)
  .pair (.pair (.seq a (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst .snd))))))
      (.seq a (.seq .snd .snd)))
    (.pair (.seq .fst .snd)
      (.pair (.pair (.seq v (.seq .fst (.seq .fst (.seq .snd .fst))))
        (.seq v (.seq .snd .fst))) (.seq .snd .snd)))

/-! The only size read by the final code is the size in the input chart. -/
theorem sending_eq (k : c.chart = litData (hopBack x).1.1)
    (z : Layers) (b : SplitState) (raw : Mem (Pile F)) (tips : Mem ℕ)
    (roots : Ids) (v : Hits F) :
    sending ((c.stageInput tips roots raw z.1 z.2,b),v) =
      finishInput w z b v.1.1.1.1.2.1 v.1.1.2.1 v.2 := by
  have r : c.chart.1.2 = x.1.1.1.1.1.2 := by rw [k];rfl
  unfold sending stageInput extractPlan finishInput
  dsimp only
  rw [r]

end NR53.Front.Look.ScanEnv
