import NR53.IbisCorrect
import NR53.LoonData

/-! Outside an opening a whole group survives, so its width cannot halve. This also identifies the disjoint union of all reported lists. -/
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

theorem mark_open (w : Look R x P) (h : flagsAt x n i.val = true) :
    w.guide.stage.pin i ∈ w.openingRoots := by
  rw [opening_self]
  by_contra g
  have e : groupSet w i ⊆ childSet w i := by
    intro j t
    exact ibis_child.mpr (congrArg Subtype.val (w.same_child g (in_group.mp t)))
  have v : widthAt w.guide.stage.pin i ≤ widthAt w.peel.pin i := card_le_card e
  have s := (w.flags_iff i).mp h
  have p := width_pos w.peel.pin i
  omega

theorem light_at (h : i ∈ w.openingRoots) :
    j₇ ∈ smallSet w i ↔ w.guide.stage.pin j₇ = i ∧ flagsAt x n j₇.val = true := by
  rw [smallSet,mem_filter,in_group]
  exact and_congr (opening_part h j₇) Iff.rfl

theorem all_lights (w : Look R x P) :
    w.openingRoots.biUnion (smallSet w) = receding w := by
  ext j
  rw [mem_biUnion]
  simp only [receding,mem_filter,mem_univ,true_and]
  exact ⟨by rintro ⟨i,t,y⟩;exact ((light_at t).mp y).2,
    fun h => ⟨_,mark_open w h,(light_at (mark_open w h)).mpr ⟨rfl,h⟩⟩⟩

theorem light_card (w : Look R x P) :
    (∑ i ∈ w.openingRoots, (smallSet w i).card) = (receding w).card := by
  rw [← all_lights,card_biUnion]
  intro i s j t e
  apply disjoint_left.mpr
  intro k u v
  exact e (((light_at s).mp u).1.symm.trans ((light_at t).mp v).1)

/-! Convert actual list iterations into a sum over the roots without an out-of-bounds term or repeated key. -/
theorem on_roots (p : Log.Listed roots w.openingRoots)
    (h : roots.1 ≤ w.openingRoots.card) (v : ℕ → ℕ) :
    NR53.Tape.expense roots v = ∑ i ∈ w.openingRoots, v i.val := by
  have e : (Finset.range roots.1).image roots.2 = w.openingRoots.image Fin.val := by
    ext k
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨j,b,rfl⟩
      exact listed_root p h ⟨j,mem_range.mp b,rfl⟩
    rintro ⟨i,g,rfl⟩
    obtain ⟨t,q,l⟩ := (p i).mp g
    exact ⟨t,mem_range.mpr q,l⟩
  have a : Set.InjOn roots.2 (Finset.range roots.1) := fun _ i _ j =>
    simple_listed p h _ (mem_range.mp i) _ (mem_range.mp j)
  have z : Set.InjOn Fin.val (w.openingRoots : Set (Fin n)) := Fin.val_injective.injOn
  rw [NR53.Tape.expense,← sum_image a,e,sum_image z]

def reportTime (w : Look R x P) :=
  w.openingRoots.card * prompt n x.1.1.1.1.1.2 + (receding w).card + 1

theorem InOrder.bill (r : InOrder w x₀ D₆ a₆) (p : Log.Listed roots w.openingRoots)
    (h : roots.1 ≤ w.openingRoots.card) :
    Borders.bill a₆ roots = reportTime w := by
  rw [Borders.bill,on_roots p h]
  have e := sum_congr (s₁:=w.openingRoots) rfl (fun i g => r.price_eq g)
  rw [e,sum_add_distrib,light_card,sum_const,smul_eq_mul];rfl

/-! Exact agreement as memories, including the default value on unused indices. -/
theorem InOrder.marked (r : InOrder w x₀ D₆ a₆) (p : Log.Listed roots w.openingRoots)
    (h : roots.1 ≤ w.openingRoots.card) (k : ℕ) :
    hit (Borders.sheet a₆ roots).2.1 k ↔
      ∃ j : Fin n, j.val = k ∧ flagsAt x n j.val = true := by
  rw [(sheet_marks ..).1]
  constructor
  · rintro ⟨t,v,l⟩
    obtain ⟨i,g,rfl⟩ := listed_root p h v
    obtain ⟨j,u,a⟩ := ((r.answer g).2.hit_iff _).mp l
    exact ⟨j,a,((light_at g).mp u).2⟩
  rintro ⟨j,rfl,l⟩
  have b := mark_open w l
  exact ⟨_,(p _).mp b,((r.answer b).2.has j).mpr ((light_at b).mpr ⟨rfl,l⟩)⟩

theorem InOrder.mask (r : InOrder w x₀ D₆ a₆) (p : Log.Listed roots w.openingRoots)
    (h : roots.1 ≤ w.openingRoots.card) :
    (Borders.sheet a₆ roots).2.1.2 = flagsAt x n := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [(sheet_exact ..).1.2,r.marked p h]
  constructor
  · rintro ⟨j,rfl,y⟩;exact y
  intro b
  by_cases l : k < n
  · exact ⟨⟨k,l⟩,rfl,b⟩
  have q : flagsAt x n k = false := by
    let c := setup x n (logFactor n)
    let p := tab 0 n (stageKey c)
    let j := (litData (hopBack x).1.1).2.1
    exact tab_out false (fun t => !wideAt (contact x) t &&
      !(decide (Front.tally n p (p t) < 2 * Front.tally n j (j t)))) (le_of_not_gt l)
  rw [q] at b
  exact Bool.noConfusion b

theorem active_due (w : Look R x P) (i : Fin n) (u : w.guide.active i) :
    i ∈ w.openingRoots ↔ w.opening (w.parts.ofAxis i) := by
  refine ⟨fun h => (root_open h).1,fun h => ?_⟩
  have b := (w.low_active u (by rw [w.shortening _ h];decide)).2
  exact mem_filter.mpr ⟨mem_univ _,h,b⟩

theorem root_flip (a₆ : Kit F) (p : Log.Listed roots w.openingRoots)
    (i : Fin n) (u : w.guide.active i) :
    (Borders.sheet a₆ roots).2.2.2 i.val = true ↔ w.opening (w.parts.ofAxis i) := by
  rw [(sheet_exact ..).2.2,(sheet_marks ..).2]
  exact (p i).symm.trans (active_due w i u)

/-! Install the two computed tables into the original scan specification. -/
theorem InOrder.outline (r : InOrder w x₀ D₆ a₆) (p : Log.Listed roots w.openingRoots) :
    w.Outline a₆.2.2.2 (Borders.sheet a₆ roots).1.1 (Borders.sheet a₆ roots).1.2 := by
  constructor
  · intro i
    by_cases a : i ∈ w.openingRoots
    · rw [(sheet_at ((p i).mp a) a₆).2]
      exact (r.answer a).2.1
    have t := sheet_read a₆ roots i.val
    rw [ite_eq_right (show ¬Reserve.occurs roots i.val from mt (p i).mpr a)] at t
    rw [(Prod.mk.inj t).2];exact blank_exact
  · intro i y g k
    have a := (active_due w i y).mpr g
    rw [(sheet_at ((p i).mp a) a₆).2,(r.answer a).2.hit_iff]
    apply exists_congr
    intro j
    rw [smallSet,mem_filter,in_group]
    exact and_comm
  intro i y g
  have a := (active_due w i y).mpr g
  rw [(sheet_at ((p i).mp a) a₆).1]
  exact (r.answer a).1

end NR53.Front.Look.ScanEnv
