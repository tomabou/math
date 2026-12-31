import NR53.KiteStart
import NR53.GullResult
import NR53.OwlProgram
import NR53.OwlShort
import NR53.SparseUpdateCache
import NR53.UncutThin

/-! The permanent search index only needs a bound on the total number of saved pivots. -/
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
variable {bs : Borders.Lines} {a₈ : Kit F} {C₈ C₉ : ℕ}
variable {order₉ : Bins} {r₉ : w.Docket} {x₉ : Fin n} {N₉ D₉ : ℕ}

theorem entry_height (w : Look R x P) (a : Ordered n x)
    (v : Phys.Reader.Collect.mass n (Phys.Roll.layer x) ≤ D₆) :
    BranchOrder.Short (BranchOrder.chart n x) D₆ := by
  apply initial_short a _ v
  intro i
  rw [w.state.root.data.hub]
  exact Fin.isLt _

theorem entry_groups (p : ∀ i : Fin n, b₃ i.val = (f i).val) :
    LiveGroups f (fileFrom n (tab 0 n b₃)) := by
  refine ⟨⟨fileFrom_exact _ _,fun i => ?_⟩,fun i e => tab_out _ _ e⟩
  exact (tab_in _ _ i.isLt).trans (p i)

theorem entry_side (a : Filed f a₃) (m : ℕ) :
    BySide m f (fileFrom n (sidesFrom n m a₃.1)) := by
  refine ⟨fileFrom_exact _ _,fun i => ?_⟩
  change sidesFrom n m a₃.1 i.val = _
  rw [sidesFrom_eq _ _ i.isLt,a.key]

/-! Agreement outside the stored range includes the empty-key case. -/
theorem entry_sorted (a : Filed w.guide.stage.pin a₃) (r : ActiveRead w g)
    (b : BySide x.1.1.1.1.1.2 w.guide.stage.pin a₄) :
    During w w.guide.stage.pin
      (Reserve.Strand.refresh a₃ g a₄ (Reserve.base,Reserve.base) (serial n)) := by
  apply sorted_refresh a r (fun _ _ u => u) b
  intro s k e
  have t := mt (serial_occurs n k).mpr e
  have q : Bundle.choose (Reserve.base,Reserve.base) s k = Reserve.blank := by
    cases s <;> rfl
  rw [q]
  refine ⟨Reserve.blank_exact,fun j => ?_⟩
  constructor
  · rintro ⟨i,b,_⟩
    exact False.elim (Nat.not_lt_zero i b)
  rintro ⟨i,_,l,_⟩
  exact (t (l ▸ (w.guide.stage.pin i).isLt)).elim

theorem first_valid (a : ∀ i : Fin n, b₃ i.val = (w.guide.stage.pin i).val)
    (r : ActiveRead w g) :
    let z := firstRun ((n,x.1.1.1.1.1.2),b₃,g)
    Regime w z.1 ∧ Companions n z.1.1.1 z.2 := by
  have e := entry_groups (f:=w.guide.stage.pin) a
  have b := entry_side e.toFiled x.1.1.1.1.1.2
  exact ⟨⟨e,b,entry_sorted e.toFiled r b⟩,e.sync.start_pages⟩

/-! The initial search directory needs no discarded submatrix. Read the group keys from the clock already used by the numerical controller. -/
section
open Front.Pulse.Journal
variable {σ₈ : Stream.Stamp}

abbrev EntryInfo (F : Type) := Cabinet F × ℕ × Stream.Stamp × Log.Book
abbrev EntryTables := Borders.Lines × FirstData

def makeTables (a : Code F (BranchOrder.Chart F × ℕ) Borders.Lines)
    (b : Code F FirstInput FirstData) : Code F (EntryInfo F) EntryTables :=
  let z : Code F (EntryInfo F) _ := .fst
  let v := z.seq (.seq .fst (.seq .fst (.seq .fst .fst)))
  let c : Code F (EntryInfo F) _ := .snd
  .pair ((Code.pair (.pair (v.seq .fst)
    (.pair (v.seq (.seq .snd .fst)) (z.seq .snd))) (c.seq .fst)).seq a)
    ((Code.pair (v.seq .fst) (.pair
      (c.seq (.seq .snd (.seq .fst (.seq .snd (.seq .fst .fst))))) (c.seq (.seq .snd .snd)))).seq b)

def directed (_w : Look R x P) (d : ℕ) (p : Stream.Stamp) (g : Log.Book) : EntryTables :=
  (Borders.directory (BranchOrder.chart n x) d,firstRun ((n,x.1.1.1.1.1.2),Stream.pins p,g))

theorem directory_thin (x : Cabinet F) (n d : ℕ) :
    Borders.directory (BranchOrder.chart n (thin x)) d =
      Borders.directory (BranchOrder.chart n x) d := rfl

theorem short_thin (x : Cabinet F) (n d : ℕ) :
    BranchOrder.Short (BranchOrder.chart n (thin x)) d ↔
      BranchOrder.Short (BranchOrder.chart n x) d := Iff.rfl

/-! The clock and the controller use exactly the same input number of axes. -/
theorem makeTables_run (w : Look R x P) (d : ℕ) (p : Stream.Stamp) (g : Log.Book)
    (a : Code F (BranchOrder.Chart F × ℕ) Borders.Lines) (b : Code F FirstInput FirstData) :
    let r := a.run (BranchOrder.chart n (thin x),d)
    let s := b.run ((n,x.1.1.1.1.1.2),Stream.pins p,g)
    (makeTables a b).run (thin x,d,p,g) = ((r.1,s.1),r.2+s.2) := by
  simp only [makeTables,Code.run,zero_add,thin,thinPacket,thinData,BranchOrder.chart,Stream.pins]
  have l : x.1.1.1.1.1 = (n,x.1.1.1.1.1.2) :=
    Prod.ext w.state.root.data.length rfl
  rw [l]

theorem directed_spec (w : Look R x P) (d : ℕ) (p : Stream.Represents σ₈ x)
    (a : ActiveRead w g) :
    let b := directed w d σ₈ g
    Regime w b.2.1 ∧ Companions n b.2.1.1.1 b.2.2 := by
  exact first_valid (SparseUpdate.pin w p) a

/-! Combined initialization for all tables used for group lookup. -/
set_option maxHeartbeats 1000000 in
theorem initialize_tables (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (EntryInfo F) EntryTables) (C : ℕ),
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P)
      {d : ℕ} {σ : Stream.Stamp} {g : Log.Book},
      Ordered n x → Phys.Reader.Collect.mass n (Phys.Roll.layer x) ≤ d →
      Stream.Represents σ x → ActiveRead w g →
      let z := p.run (thin x,d,σ,g)
      z.1.1 = Borders.directory (BranchOrder.chart n x) d ∧
        Regime w z.1.2.1 ∧ Companions n z.1.2.1.1.1 z.1.2.2 ∧
        z.2 ≤ C*BranchOrder.buildTime (BranchOrder.chart n x) d := by
  obtain ⟨a,C,u⟩ := directory_program F
  obtain ⟨b,E,v⟩ := first_program F
  refine ⟨makeTables a b,C+E,?_⟩
  intro n U H _ D R x P w d σ g o t k l
  obtain ⟨p,r⟩ := u _ _ ((short_thin x n d).mpr (entry_height w o t))
  obtain ⟨q,s⟩ := v ((n,x.1.1.1.1.1.2),Stream.pins σ,g)
  obtain ⟨e,f⟩ := directed_spec w d k l
  dsimp only
  rw [makeTables_run w,p,q,directory_thin]
  refine ⟨rfl,e,f,?_⟩
  rw [add_mul]
  exact Nat.add_le_add r (s.trans (Nat.mul_le_mul_left E (by
    unfold BranchOrder.buildTime BranchOrder.chart
    dsimp only
    omega)))

end

end NR53.Front.Look.ScanEnv
