import NR53.VergeAway
import NR53.VergePaint
import NR53.VergeUnion

/-! An unchanged stage key retains exactly the required passive list for both matrix sides. -/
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

section

include y in
theorem OnSide.next (h : OnSide w w.guide.stage.pin side₀ k d)
    (b : untouchedKey w.guide.stage.pin A k)
    (m : ∀ i, (w.guide.stage.pin i).val = k ↔ (y.guide.stage.pin i).val = k)
    (e : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (u : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i) :
    OnSide y y.guide.stage.pin side₀ k d := by
  refine ⟨h.1,fun j => (h.2 j).trans (exists_congr fun i =>
    and_congr Iff.rfl ?_)⟩
  by_cases q : (w.guide.stage.pin i).val = k
  · have v := fixed_velocity y i (fun l a =>
      let h := b l ((congrArg Fin.val a).trans q)
      ⟨(e l h).symm,u l h⟩)
    exact and_congr (m i) (and_congr (by rw [v]) Iff.rfl)
  simp only [← m i,q,false_and]

end

/-! The physical lists by side and the passivity projections maintained for a stage. -/
section
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}

def SortedFor (w : Look R x P) (f : Fin n → Fin n) (q : SortedSides) :=
  BySide x.1.1.1.1.1.2 f q.1 ∧ During w f q.2

def transition (m : ℕ) (a b c : Filing) (g : Log.Book) (q : SortedSides) (d : Ids) :
    Reserve.Strand.Transfer :=
  (((m,a.1,b.1),c,g),q,d)

theorem sorted_refresh (a : Filed w.guide.stage.pin a₃) (s : ActiveRead w g)
    (v : Finer w f₁) (q : BySide x.1.1.1.1.1.2 f₁ t₇)
    (e : ∀ b k, ¬ Reserve.occurs src k → OnSide w f₁ b k (Bundle.choose u₄ b k)) :
    During w f₁ (Reserve.Strand.refresh a₃ g t₇ u₄ src) := by
  intro b k
  rw [refresh_at]
  split
  · exact byKey_exact a v s q b k
  next z => exact e b k z

theorem in_child (p : SortedFor w w.guide.stage.pin u₈)
    (a : Filed w.guide.stage.pin a₃) (s : ActiveRead w g) (q : Filed w.childHub a₄)
    (r : ListsAxes d (splitting w)) :
    SortedFor w w.childHub (repaint (transition x.1.1.1.1.1.2 a₃ a₄ a₃ g u₈ d.1)) := by
  have h (i) (e : i ∉ splitting w) : w.guide.stage.pin i = w.childHub i :=
    by_contra fun z => e (mem_filter.mpr ⟨mem_univ _,z⟩)
  have e := p.1.move q r h
  refine ⟨e,sorted_refresh a s (child_finer w) e ?_⟩
  intro b k z
  exact (p.2 b k).refine (untouched a q r h z).2

/-! The next passivity directory follows from an edit cover for activity and labels. -/
section

include y in
theorem in_stage (p : SortedFor w w.guide.stage.pin u₈)
    (a : Filed w.guide.stage.pin a₃) (s : ActiveRead y g) (q : Filed y.guide.stage.pin a₄)
    (r : ListsAxes d A) (h : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (v : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i) :
    SortedFor y y.guide.stage.pin (repaint (transition x.1.1.1.1.1.2 a₃ a₄ a₄ g u₈ d.1)) := by
  have e := p.1.move q r h
  refine ⟨e,sorted_refresh q s (fun _ _ b => b) e ?_⟩
  intro b k z
  obtain ⟨l,m⟩ := untouched a q r h z
  exact (p.2 b k).next y l m h v

end

/-! The actual union of split, merge, and activity edits suffices on the next layer. -/
section

include y in
theorem Scanned.final_sorted (p : Scanned u s d₀ T t e j m l)
    (a : Filed w.guide.stage.pin a₃) (o : SortedFor w w.guide.stage.pin u₈)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (d₁ : ListsAxes d (splitting w)) (d₂ : ListsAxes handle y.relabeled)
    (g₀ : ActiveRead y g) (a₁ : Filed y.guide.stage.pin a₄) :
    SortedFor y y.guide.stage.pin (repaint (transition x.1.1.1.1.1.2 a₃ a₄ a₄ g u₈
      (edits d handle (c.changesAt s roots)).1)) := by
  have t := front_axes (n:=n) (simple_changes c s roots) (fun _ e => p.front_bound y r q b e)
  exact in_stage y o a g₀ a₁ (join_lists d₁ d₂ t) (fun _ h => edit_pins y h)
    (fun _ h => p.edit_active y r q h)

end

end

end NR53.Front.Look.ScanEnv
