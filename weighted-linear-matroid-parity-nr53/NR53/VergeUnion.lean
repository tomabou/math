import NR53.DawnExact

/-! Three address lists join without repetitions or uncharged set operations. -/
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

theorem join_lists {A B C : Finset (Fin n)} {a b d : Reserve.Shelf}
    (r : ListsAxes a A) (s : ListsAxes b B) (t : ListsAxes d C) :
    ListsAxes (union3 a.1 b.1 d.1) (A ∪ B ∪ C) := by
  refine ⟨union3_exact ..,?_⟩
  rw [axes,image_union,image_union]
  ext j
  rw [← Cue.occurs_iff,mem_union,mem_union,← show Log.Renew.ids a.1 = A.image Fin.val from r.2,
    ← show Log.Renew.ids b.1 = B.image Fin.val from s.2,
    ← show Log.Renew.ids d.1 = C.image Fin.val from t.2,← Cue.occurs_iff,← Cue.occurs_iff,
    ← Cue.occurs_iff]
  exact union3_hit ..

/-! The two label edit sets and the rank frontier cover every change needed by the next directory. -/
section

def edits (d u v : Reserve.Shelf) := union3 d.1 u.1 v.1

def frontAxes (n : ℕ) (d : Reserve.Shelf) :=
  univ.filter (fun i : Fin n => hit d i.val)

theorem front_axes (e : Reserve.Exact d) (z : ∀ k, hit d k → k < n) :
    ListsAxes d (frontAxes n d) := by
  refine ⟨e,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  constructor
  · intro h
    exact ⟨⟨k,z _ h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rintro ⟨i,t,rfl⟩
  exact (mem_filter.mp t).2

def allEdits (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (s : Reserve.Shelf) := splitting w ∪ y.relabeled ∪ frontAxes n s

include y in
theorem edit_pins (v : i ∉ allEdits w y handle) :
    w.guide.stage.pin i = y.guide.stage.pin i := by
  have a : w.guide.stage.pin i = w.childHub i := by
    by_contra g
    exact v (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,g⟩)))
  exact a.trans (by_contra fun g =>
    v (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))))

include y in
theorem Scanned.edit_active (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (z : Log.Listed roots w.openingRoots)
    (v : i ∉ allEdits w y (c.changesAt s roots)) :
    w.guide.active i ↔ y.guide.active i :=
  p.frozen y r z (fun f => v (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,f⟩)))

end

end NR53.Front.Look.ScanEnv
