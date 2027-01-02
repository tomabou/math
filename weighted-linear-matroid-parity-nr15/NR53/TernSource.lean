import NR53.HeronUnion
import NR53.LoonData

/-! The initial depth sum and the number of pending openings pay for every output and every pair of binary searches along a complete run. -/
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
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}
open Reserve.Borders
variable {x₀ : Cabinet F} {D₆ : ℕ} {i₆ j₆ k₆ : Fin n}
  {b₆ : Borders.Task F} {f₆ : Fin n → Fin n} {A₆ : Finset (Fin n)}
  {z₆ : Reserve.Shelf}
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}
variable {j₇ : Fin n} {a₇ : Kit F} {b₇ : Borders.Board}

section

def stock (w : Look R x P) := w.dueSum * prompt n x.1.1.1.1.1.2 + depthSum w

theorem stock_initial (w : Look R x P) :
    stock w ≤ w.dueSum * prompt n x.1.1.1.1.1.2 + n * Nat.log 2 n :=
  Nat.add_le_add_left (depthSum_le w) _

include y in
theorem report_step :
    reportTime w + stock y ≤ stock w + 1 := by
  have a := Nat.mul_le_mul_right (prompt n x.1.1.1.1.1.2) (w.pay_roots y)
  rw [Nat.add_mul] at a
  have b := depthSum_step y
  unfold reportTime stock
  rw [show (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 from rfl]
  omega

theorem InOrder.run {p : Code F (Kit F × Ids) Borders.Board} {C : ℕ}
    (r : InOrder w x₀ D₆ a₆) (u : Log.Listed roots w.openingRoots)
    (h : roots.1 ≤ w.openingRoots.card)
    (q : ∀ z d, (∀ i, Reserve.occurs d i → Borders.Fit (z,i)) →
      (p.run (z,d)).1 = Borders.sheet z d ∧ (p.run (z,d)).2 ≤ C*Borders.bill z d) :
    (p.run (a₆,roots)).1 = Borders.sheet a₆ roots ∧
      (p.run (a₆,roots)).2 ≤ C*reportTime w := by
  rw [← r.bill u h]
  apply q
  intro i v
  obtain ⟨j,g,rfl⟩ := listed_root u h v
  exact r.fit g

end

/-! The physical input no longer has a child-maximum table, light lists or either of their masks. Priorities are taken from the manual already in use. -/
section
variable {bs : Borders.Lines} {a₈ : Kit F} {C₈ C₉ : ℕ}

abbrev PreScan (F : Type) :=
  ((ℕ × Borders.Lines) × Mem (Pile F) × Layers) ×
    ((((ℕ × ℕ) × Mem F) × Splice.Manual F) × (Scope.Plate F × ℕ) × Alarm.Record) ×
    (MemoRef × Mem ℕ) × Mem ℕ × Ids

def beforeQuery (z : PreScan F) : Kit F × Ids :=
  ((z.1.1,z.1.2.2.1,z.1.2.1,z.2.1.1.2.2.2),z.2.2.2.2)

def beforePass (a : PreScan F) (b : Borders.Board) : StartParts F :=
  let v := a.2.1
  (((v.1,v.2.1,v.2.2,b.1,b.2.1.2,b.2.2.2),a.2.2),a.1.2)

def sourceKit (c : w.ScanEnv) (raw : Mem (Pile F)) (z : Layers)
    (bs : Borders.Lines) : Kit F := ((x.1.1.1.1.1.2,bs),z.1,raw,c.base)

/-! Projection and pairing only connect the two programs. The fuel of the composition is the sum of their actual run costs. -/
def toQuery (F : Type) : Code F (PreScan F) (Kit F × Ids) :=
  let u : Code F (PreScan F) _ := .fst
  let v : Code F (PreScan F) _ := .snd
  .pair (.pair (u.seq .fst) (.pair (u.seq (.seq .snd (.seq .snd .fst)))
    (.pair (u.seq (.seq .snd .fst)) (v.seq (.seq .fst (.seq .fst (.seq .snd (.seq .snd .snd))))))))
    (v.seq (.seq .snd (.seq .snd .snd)))

def toStage (F : Type) : Code F (PreScan F × Borders.Board) (StartParts F) :=
  let v : Code F (PreScan F × Borders.Board) _ := .seq .fst (.seq .snd .fst)
  .pair (.pair (.pair (v.seq .fst) (.pair (v.seq (.seq .snd .fst)) (.pair (v.seq (.seq .snd .snd))
    (.pair (.seq .snd .fst) (.pair (.seq .snd (.seq .snd (.seq .fst .snd)))
      (.seq .snd (.seq .snd (.seq .snd .snd))))))))
    (.seq .fst (.seq .snd .snd))) (.seq .fst (.seq .fst .snd))

def openingPass (u : Code F (Kit F × Ids) Borders.Board)
    (p : Code F (StartParts F) X) : Code F (PreScan F) X :=
  (.pair .id ((toQuery F).seq u) : Code F (PreScan F) _).seq ((toStage F).seq p)

theorem openingPass_run (u : Code F (Kit F × Ids) Borders.Board)
    (p : Code F (StartParts F) X) (z : PreScan F) :
    let a := u.run (beforeQuery z)
    let b := p.run (beforePass z a.1)
    (openingPass u p).run z = (b.1,a.2+b.2) := by
  simp only [openingPass,toStage,toQuery,beforeQuery,beforePass,Code.run,zero_add]

end

end NR53.Front.Look.ScanEnv
