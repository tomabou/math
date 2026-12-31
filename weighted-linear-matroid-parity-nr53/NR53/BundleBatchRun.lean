import NR53.BundleBatchEvent
import NR53.BundleRenewOutput
import NR53.LadderSeedState

/-! An end-to-end event execution with the metadata pass priced separately from the sparse scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot

section
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {base old ranks : Mem ℕ}
  {i j : Fin n} {k l β : ℕ}
open Reserve.ByKey
open Reserve.Panel Skew.Hubs.EndTime Wedge.Ladder
variable {J H' dim : ℕ} {S : Finset ℕ} {book₀ : OrderTree.Log.Book}
  {π₀ : Alarm.Plan} {d : Alarm.Record} {pl : Scope.Plate F} {c : w.ScanEnv}
  {tabs : Tables} {roots : Reserve.Shelf}
namespace EventData
variable (a : EventData w)

end EventData
end

/-! Finite memory for a complete cursor. Materialize exactly the ranges read by the forward and backward invariants. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
open Reserve.Recall Skew.Hubs.Guide Classical
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label} {b₀ : EventData w}

def copyOf (n : ℕ) (o : Reserve.Office F) : Reserve.Office F :=
  (((o.1.1.1,tab (false,0,0) n o.1.1.2.1,tab 0 n o.1.1.2.2),
    tab 0 (n+2) o.1.2.1,o.1.2.2),o.2.1,tab (0,0,false) n o.2.2)

theorem copy_valid (q : Reserve.Implements w.afterHubs o b d₀)
    (r : Delayed.Fresh d₀.L d₀.order d₀.next) (l : d₀.next ≤ n+2) :
    Reserve.Implements w.afterHubs (copyOf n o) b d₀ := by
  obtain ⟨f,g⟩ := q
  refine ⟨⟨⟨f.data,⟨?_,?_⟩,?_,f.order⟩,?_,?_,f.next⟩,⟨g.height,g.tree,?_⟩⟩
  · intro i
    simp only [copyOf,tab_in _ _ i.isLt,f.book.flag]
  · intro i v
    simp only [copyOf,tab_in _ _ i.isLt]
    exact f.book.matchV i v
  · intro i v
    exact (tab_in 0 _ i.isLt).trans (f.time i v)
  · intro i v
    exact (tab_in 0 _ ((r.2 i v).trans_le l)).trans (f.back i v)
  · exact (tab_in 0 _ (r.1.trans_le l)).trans f.source
  intro u
  have h : addr w.afterHubs (w.afterHubs.leader d₀.M u) < n :=
    (w.afterHubs.hub _).isLt
  simpa only [copyOf,atKey,tab_in _ _ h] using g.cells u

/-! The copied desk still implements the very posting history returned by the sparse scan. -/
def cursor (n : ℕ) (a : Front.Data F) (s : Pause F) : Cursor F :=
  (((fun _ => false),(copyOf n (asOffice a s.1.1),s.1.2.1),
    Reserve.nil,fun _ => false),s.2,emptyNames)

def outCursor (c : w.ScanEnv) (s : Pause F) := cursor n c.chart s
def outOffice (c : w.ScanEnv) (s : Pause F) := (c.outCursor s).1.2.1.1

theorem Scanned.limit (p : Scanned u s d₀ T t e j m l) : d₀.next ≤ n+2 := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  exact (w.scan_stamps c.ranked c.schedule z).2

theorem Scanned.pure (p : Scanned u s d₀ T t e j m l) :
    Delayed.Good c.V Set.univ w.fixedOld d₀ := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  exact (w.scan_good c.ranked c.schedule c.V z).1

theorem Scanned.out (p : Scanned u s d₀ T t e j m l) :
    Reserve.Implements w.afterHubs (c.outOffice s) c.β d₀ :=
  copy_valid p.office_ok p.pure.fresh p.limit

theorem Scanned.buffer (p : Scanned u s d₀ T t e j m l) :
    ∃ l, w.Buffer c.events c.β d₀ (c.outCursor s).1.2.1 l := by
  obtain ⟨z,_,_,_,_,_,_,_,q,_⟩ := p.history
  obtain ⟨_,a⟩ := q.whole
  exact ⟨_,w.final_chain a,p.out,q.ready,q.lists⟩

end

end NR53.Front.Look.ScanEnv
