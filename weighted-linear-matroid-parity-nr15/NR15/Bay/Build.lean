import NR15.Bay.Book
import NR15.Marina.Post
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}

open NR53.Repair.Actual.Forest
namespace Return
variable (a : Return δ k x)
abbrev memory := Marina.finish (t₁ x).pairs (wide₁ x) (poi x) (reply x) a.b.state a.table a.q.marked
abbrev frame : Digit.Frame F :=
  ((reply x,(ground x).1.2.1,a.new),alloc x,a.memory)

theorem entry : Chart.Tracks (t₁ x).array.matrix (occupied x) (live x) a.new.1 a.memory ∧
    Chart.Sides (occupied x) a.new.1 := by
  obtain ⟨C,π,f⟩ := a.q.z.e.filed
  have h := a.q.z.e.job.side
  rw [row_bits,a.q.z.e.job.rows] at h
  have b : Chart.Recorded (t₁ x).array.matrix (occupied x) (Branched.layout a.q.z.τ)
      a.table a.q.marked := a.q.account
  exact Marina.final_marks a.r.receipt f a.q.z.e.colors h b (saved x).sides

theorem stored : Digit.Stored (t₁ x).array.matrix (t₁ x).charge ((t₁ x).read a.frame) a.frame := by
  obtain ⟨b,o,_⟩ := a.complete
  exact ⟨rfl,b,o,a.entry.2,a.entry.1,
    a.posted.rows.trans (saved x).rows,a.posted.size.trans (saved x).span⟩

open NR53.Front.Archive
theorem fresh {n : ℕ} (w : 20*((t₁ x).pairs+(t₁ x).rows) ≤ n) : Renew.Fresh a.frame n := by
  have h : 10*wide₁ x ≤ n := by
    have j : wide₁ x ≤ 2*((t₁ x).pairs+(t₁ x).rows) := (saved x).span
    omega
  have b := a.posted
  refine ⟨b.size.trans (by omega),fun i => ((file_towers a.pack.1 i).2.trans b.count).trans h,?_,?_⟩
  · exact ((count_refresh a.pack).trans b.count).trans h
  exact fun i => (file_towers a.pack.1 i).1

theorem reset {t : Digit.Stage F} {y s : Digit.Frame F}
    (q : Crest.Marked t s) (e : t.read y = t.read s)
    (a : Digit.Stored t.array.matrix t.charge (t.read y) y)
    (w : Digit.Sums y) (f : Renew.Fresh y (Study.span t)) :
    Crest.Marked t y := by
  have u : Renew.Fresh y (200*Study.span t) :=
    ⟨f.span.trans (by omega),fun i => (f.short i).trans (by omega),f.thin.trans (by omega),f.empty⟩
  have z : 1 ≤ 200*Study.span t := by have := (Study.sup t).2.2.1;omega
  refine ⟨⟨a,w,u.light z (a.full.reader_ready w),?_⟩,?_,?_⟩
  · rw [e];exact q.prepared
  · rw [e];exact q.marks
  rw [e];exact q.unique

theorem view : (t₁ x).read a.frame =
    (t₁ x).read (Crest.update (t₁ x) (s₁ x) x.o (2*(t₁ x).rows)) := by
  simp only [Digit.Stage.read,Digit.view,Digit.tree,frame,Crest.update,Inspect.revise,
    Inspect.send,Crest.pivot,Renew.turn,Renew.fresh,ground,reply,alloc]

theorem sums : Digit.Sums a.frame := by
  change Rounds.Summed a.new.1.1
  exact a.complete.2.2.1

theorem marked : Crest.Marked (t₁ x) a.frame := by
  have b : Crest.Marked (t₁ x) (Crest.update (t₁ x) (s₁ x) x.o (2*(t₁ x).rows)) :=
    x.v.marked.budget_ok x.correct le_rfl
  exact reset b a.view a.stored a.sums (a.fresh (n:=Study.span (t₁ x)) le_rfl)
end Return

end NR15.Bay
