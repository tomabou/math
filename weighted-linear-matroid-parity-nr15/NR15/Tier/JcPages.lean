import NR15.Tier.JaShade
import NR15.Tier.GgGroup
import NR15.Bar.File
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

open NR15.Radius NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
local notation "S₀" => batch n d p H v old newer z x


theorem raised_colors (e : Bar.File τ z x d) :
    readColors n (S₀).start = rowBits n (S₀).run.file.rows := by
  change readColors n x = rowBits n d
  rw [e.side,row_bits,e.rows]

theorem first_rows (e : Bar.File τ z x d) :
    Glue.RowFirst n (S₀).run.lit := by
  intro i a j b c r
  have g := raised_colors (v:=v) (old:=old) (newer:=newer) (H:=H) e
  have t (i : Fin n) : (S₀).run.lit i.val = true ↔ i.val < d := by
    change readColors n (S₀).start i = true ↔ _
    rw [g];exact decide_eq_true_iff
  exact ((t ⟨i,a⟩).mp c).trans_le (le_of_not_gt (fun y => r ((t ⟨j,b⟩).mpr y)))

theorem tinted (e : Bar.File τ z x d) :
    Tinted n d (S₀).tape (S₀).runs := by
  have t := uniform_pages e.reader.valid
  change NR15.Radius.Uniform (readColors n x) (S₀).tape (S₀).runs.1 _ at t
  rw [e.side,row_bits,e.rows] at t
  exact ⟨_,t⟩

theorem clipped (e : Bar.File τ z x d)
    (a : Holds A c L J S (Branched.layout τ) d v l x) :
    Coat.Short (rowBits n d) (S₀).tape := by
  let s := stageJob n (prior n z x).1 (prior n z x).2
  let : NeZero s.width := (inferInstance : NeZero n)
  have g : Coat.Short (colors s.width (prior n z x).1.1.2.1) s.refreshed :=
    short_job e.reader.valid (Coat.trimmed e.shape.faithful (e.trace a))
  change Coat.Short (readColors n x) (S₀).tape at g
  rwa [e.side,row_bits,e.rows] at g

theorem broad_tape (e : Bar.File τ z x d)
    (a : Holds A c L J S (Branched.layout τ) d v l x) :
    Wide n (S₀).tape := by
  obtain ⟨_,_,g⟩ := e.trace a
  let s := stageJob n (prior n z x).1 (prior n z x).2
  intro k h
  change ¬Fold.Tiny (zone s.width s.refreshed k)
  rw [Forest.fresh_zone s k h]
  exact wide g _ h

end NR15.Shoal
