import NR53.WrenResult
import NR53.CraneStem
import NR53.PiperInput
import NR53.BranchZoneMain
import NR53.LiningWidths

/-! The table is reused for every opening. Its row count and static forest come from the initial physical state. -/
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

structure InOrder (w : Look R x P) (x₀ : Cabinet F) (D₆ : ℕ) (a : Kit F) : Prop where
  start : Bands.Ordered n x₀
  now : Bands.Ordered n x
  still : w.Static x₀
  rows : x₀.1.1.1.1.1.2 = x.1.1.1.1.1.2
  count : a.1.1 = x₀.1.1.1.1.1.2
  fits : x₀.1.1.1.1.1.2 ≤ n
  height : BranchOrder.Short (BranchOrder.chart n x₀) D₆
  directory : a.1.2 = Borders.directory (BranchOrder.chart n x₀) D₆
  index : Filed w.guide.stage.pin a.2.1
  headers : HeaderReads w a.2.2.1
  order : w.Conforms a.2.2.2

def groupSet (w : Look R x P) (i : Fin n) :=
  univ.filter fun j => w.guide.stage.pin j = w.guide.stage.pin i
def childSet (w : Look R x P) (i : Fin n) :=
  univ.filter fun j => w.peel.pin j = w.peel.pin i

theorem in_group : j₆ ∈ groupSet w i ↔ j₆ ∈ w.groupOf i := by
  simp only [groupSet,mem_filter,mem_univ,true_and]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem ibis_child : j₆ ∈ childSet w i ↔ j₆ ∈ w.splitOf i := by
  simp only [childSet,mem_filter,mem_univ,true_and,splitOf,Set.mem_ofPred_eq]

theorem split_sub (w : Look R x P) (i : Fin n) : childSet w i ⊆ groupSet w i :=
  fun _ t => in_group.mpr (w.within_group (ibis_child.mp t))

theorem split_row (o : Bands.Ordered n x) (v : 2 < widthAt w.peel.pin i) :
    ∃ j ∈ w.splitOf i, j.val < x.1.1.1.1.1.2 := by
  have h := (o.hop w) i
  simp only [(printed w.next.root.data).1,home_iff] at h
  have e : binary (Skew.Hubs.side (Front.small n x.1.1.1.1.1.2)) (w.splitOf i) := by
    rw [show w.splitOf i = {j | w.peel.hubs.ofAxis j = w.peel.hubs.ofAxis i}
      from Set.ext (fun _ => ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)]
    exact h.thin.small
  by_contra a
  obtain ⟨r,t,q⟩ := e (fun j u => by
    have f : ¬j.val < x.1.1.1.1.1.2 := fun d => a ⟨j,u,d⟩
    simp [Skew.Hubs.side,Front.small,f])
  have b : childSet w i ⊆ {r,t} := fun j l => by
    rw [mem_insert,mem_singleton]
    exact q _ (ibis_child.mp l)
  exact v.not_ge ((card_le_card b).trans ((card_insert_le ..).trans (by simp)))

/-! Check the two probes directly against the old filing and saved pointers. Outside a parent the child read is masked. -/
section
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}

theorem InOrder.own (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) (j : Fin n) :
    Borders.owner (a₆,i.val) j.val = true ↔ j ∈ w.groupOf i := by
  simp only [Borders.owner,r.index.key,decide_eq_true_eq,Fin.val_inj]
  exact (opening_part h j).symm

theorem InOrder.whole_group (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    ListsAxes (Borders.whole (a₆,i.val)) (groupSet w i) := by
  obtain ⟨e,t⟩ := r.index.folders i.val
  refine ⟨e,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (a₆.2.1.2.1 i.val) k ↔ _
  rw [t]
  simp only [groupSet,mem_filter,mem_univ,true_and,(root_open h).2.1,Fin.val_inj]
  apply exists_congr
  intro j
  exact and_comm

theorem InOrder.pin_read (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (u : j₆ ∈ w.groupOf i) :
    Borders.child (a₆,i.val) j₆.val = (w.peel.pin j₆).val := by
  have v : w.parts.ofAxis j₆ = w.parts.ofAxis i := u
  exact r.headers _ (v.symm ▸ (root_open h).1)

theorem InOrder.kept_iff (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (q : j₆ ∈ w.groupOf i) (j : Fin n) :
    Borders.kept ((a₆,i.val),j₆.val) j.val = true ↔ j ∈ w.splitOf j₆ := by
  simp only [Borders.kept,Bool.and_eq_true,r.own h,decide_eq_true_eq]
  constructor
  · rintro ⟨l,u⟩
    rw [r.pin_read h q,r.pin_read h l] at u
    exact Fin.ext u
  intro l
  refine ⟨Eq.trans (w.within_group l) q,?_⟩
  have e : j ∈ w.groupOf i := Eq.trans (w.within_group l) q
  rw [r.pin_read h e,r.pin_read h q]
  exact congrArg Fin.val l

/-! An opening with more than four members has a row, and every one of its strict-majority children has a row. -/
theorem InOrder.size_group (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    (Borders.whole (a₆,i.val)).1.1 = widthAt w.guide.stage.pin i :=
  (r.whole_group h).length

theorem InOrder.some_row (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (b : Borders.large (a₆,i.val)) : ∃ j ∈ w.groupOf i, j.val < x₀.1.1.1.1.1.2 := by
  rw [r.rows]
  by_contra q
  obtain ⟨u,v,a⟩ := w.cold_pair r.now rfl (i:=i)
    (by rw [w.shortening _ (root_open h).1];decide) q
  have l : groupSet w i ⊆ {u,v} := fun j t => by
    rw [mem_insert,mem_singleton]
    exact a _ (in_group.mp t)
  have e : (groupSet w i).card ≤ 2 := (card_le_card l).trans ((card_insert_le ..).trans (by simp))
  have z : 4 < (groupSet w i).card := ((r.whole_group h).length) ▸ b
  omega

theorem InOrder.major_row (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (b : Borders.large (a₆,i.val)) (u : j₆ ∈ w.groupOf i) (m : w.major j₆) :
    ∃ j ∈ w.splitOf j₆, j.val < x₀.1.1.1.1.1.2 := by
  rw [r.rows]
  apply split_row r.now
  have v : 4 < widthAt w.guide.stage.pin i := (r.size_group h) ▸ b
  have g : w.guide.stage.pin j₆ = w.guide.stage.pin i := congrArg Subtype.val u
  unfold major at m
  simp only [widthAt,g] at v m ⊢
  omega

/-! Apply the initial permutation to both levels of a real opening. No index has to be rebuilt after a pop. -/
theorem InOrder.arranged (r : InOrder w x₀ D₆ a₆) : Borders.Arranged a₆.1.2 := by
  rw [r.directory]
  exact Borders.arranged r.height

theorem InOrder.parent_suffix (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (b : Borders.large (a₆,i.val)) :
    Borders.Suffix a₆.1.2 (Borders.owner (a₆,i.val)) := by
  obtain ⟨_,q⟩ := r.still i (by rw [w.shortening _ (root_open h).1];decide)
  rw [r.directory]
  exact branch_suffix r.height r.start r.fits q.node (r.some_row h b) (r.own h)

theorem InOrder.child_suffix (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (u : j₆ ∈ w.groupOf i) (l : j₆.val < x₀.1.1.1.1.1.2) :
    Borders.Suffix a₆.1.2 (Borders.kept ((a₆,i.val),j₆.val)) := by
  have b : w.opening (w.parts.ofAxis j₆) :=
    Eq.symm (show w.parts.ofAxis j₆ = w.parts.ofAxis i from u) ▸ (root_open h).1
  obtain ⟨_,q⟩ := w.static_split r.still r.start (i:=j₆) (by rw [w.shortening _ b];decide)
  rw [r.directory]
  exact branch_suffix r.height r.start r.fits q.node ⟨j₆,rfl,l⟩ (r.kept_iff h u)

theorem InOrder.room (r : InOrder w x₀ D₆ a₆) : a₆.1.2.1.1 = n := by
  rw [r.directory];rfl

end

end NR53.Front.Look.ScanEnv
