import NR53.GatePaintDuo
import NR53.QuietGateRight
import NR53.ChangeLookPassive

/-! Opening an old group affects only its former pivot among the old active axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
open OrderTree
variable {J α ω : ℕ} {S : Finset ℕ} {G : OrderTree.Log.Book} {σ : Fin n → Bool}
open PriorityTree
variable {M : PriorityTree.Board} {K : Finset (Fin n)}
variable {o : Ids}

def printer (x : Cabinet F) (n β J : ℕ) (G : Log.Book) : Log.Printer F :=
  ((J,G),setup x n β)

theorem printer_maps (β J : ℕ) (G : Log.Book) : Log.Maps (printer x n β J G) w.ranksIn := by
  intro j
  change (decide (0 < j) && !decide (n < j) &&
    Reserve.oldAt (setup x n β).1 (j-1)) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    not_lt,ranksIn,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    let i : Fin n := ⟨j-1,by omega⟩
    exact ⟨i,(w.setup_old β i).mp e,Nat.sub_add_cancel a⟩
  · rintro ⟨i,g,rfl⟩
    exact ⟨⟨Nat.succ_pos _,i.isLt⟩,(w.setup_old β i).mpr g⟩

theorem attention_eq (Q : Reserve.Index) :
    w.attention Q = Log.touched w.ranksIn w.openingRoots Q := by
  ext i
  simp only [attention,Log.touched,ranksIn,openingRoots,mem_filter,mem_univ,true_and]
  have l : w.opening (w.parts.ofAxis i) → w.guide.active i → w.guide.stage.pin i = i :=
    fun h g => w.returns.sole h g
  tauto

/-! Mark all required old ranks, first at the stopping event and then at every new full registration. -/
theorem attention_seed (e : Log.Shows J S G σ w.ranksIn ρ)
    (l : Log.Listed o w.openingRoots) (d : Alarm.Record) (β : ℕ) :
    let p := printer x n β J G
    Log.blocksAt J G (w.attention (Reserve.seed x.1.1.1.1.1.2 d))
      (Log.beginAt p (Log.openings p o) d) := by
  let p := printer x n β J G
  have v := w.printer_maps β J G
  have u := Log.Shows.paint_roots (x:=p) e v l
  rw [w.attention_eq]
  exact Log.Shows.paint_seed (x:=p) e v u d

theorem attention_fan (e : Log.Shows J S G σ w.ranksIn ρ)
    (h : Log.blocksAt J G (w.attention Q) M) (a : Reserve.Good Q) (j β : ℕ) :
    Log.blocksAt J G (w.attention (Reserve.fan x.1.1.1.1.1.2 n j Q))
      (Log.extendAt (printer x n β J G) M j) := by
  rw [w.attention_eq] at h ⊢
  exact Log.Shows.paint_fan (x:=printer x n β J G) e (w.printer_maps β J G) a h j

/-! Bound the set ever marked by the final state, independently of the number of intervening order queries. -/
theorem attention_le (Q : Reserve.Index) :
    #(w.attention Q) ≤ #w.openingRoots + Reserve.volume Q (univ : Finset (Fin n)) := by
  rw [w.attention_eq]
  have e : Log.touched w.ranksIn w.openingRoots Q ⊆ w.openingRoots ∪ targets n Q := by
    intro i h
    exact mem_union.mpr ((mem_filter.mp h).2.imp_right (fun r => mem_filter.mpr ⟨mem_univ _,r⟩))
  exact (card_le_card e).trans ((card_union_le ..).trans (Nat.add_le_add_left (targets_le ..) _))

theorem attention_more {Q₁ : Reserve.Index} (h : Reserve.More Q Q₁ k) :
    w.attention Q ⊆ w.attention Q₁ := by
  intro i e
  obtain ⟨j,r⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨j,r.imp_right fun y => y.trans_le (h.bigger _)⟩

end NR53.Front.Look
