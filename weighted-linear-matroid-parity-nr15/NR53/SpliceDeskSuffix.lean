import NR53.JointOrderOps
import NR53.QuietJumpCount

/-! Split the old active positions at a logical rank. The mixed order also covers incomplete rank processing. -/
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
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}

def unpassed (ρ : Fin n → ℕ) (N : ℕ) :=
  w.ranksIn.filter fun i => N ≤ ρ i

def Spliced (J : ℕ) (S : Finset ℕ) (G : Log.Book) (ρ : Fin n → ℕ)
    (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) :=
  Log.Mixed J S G w.dye (writtenSet u.L) u.order u.next (w.unpassed ρ N) ρ

theorem unpassed_iff :
    i₁ ∈ w.unpassed ρ N ↔ w.guide.active i₁ ∧ N ≤ ρ i₁ := by
  simp [unpassed,ranksIn]

theorem unpassed_gap (e : w.Hole ρ N) :
    w.unpassed ρ (N+1) = w.unpassed ρ N := by
  ext i
  rw [w.unpassed_iff,w.unpassed_iff]
  exact and_congr_right fun h => by have := e i h;omega

theorem unpassed_next (f : Function.Injective ρ) (i : Fin n) :
    w.unpassed ρ (ρ i+1) = (w.unpassed ρ (ρ i)).erase i := by
  ext j
  rw [w.unpassed_iff,mem_erase,w.unpassed_iff]
  exact ⟨fun h => ⟨fun e => by subst j;omega,h.1,by omega⟩,
    fun h => ⟨h.2.1,by have q := mt (@f j i) h.1;omega⟩⟩

theorem written_one (A : Posted F (Fin n)) (i : Fin n) (z : Fin n → F) :
    writtenSet (A.add i z) = insert i (writtenSet A) := by
  ext j
  simp only [writtenSet,mem_filter,mem_univ,true_and,mem_insert]
  rfl

/-! A whole skipped interval needs neither deletion nor insertion. The new history and all later old leaves have the same relative order in the unchanged physical tree. -/
theorem splice_begin (d : Log.Shows J S G w.dye w.ranksIn ρ) :
    w.Spliced J S G ρ 0 (Delayed.Desk.init w.afterHubs) := by
  rw [Spliced,show w.unpassed ρ 0 = w.ranksIn by simp [unpassed]]
  have e : writtenSet (Delayed.Desk.init w.afterHubs).L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun _ h => (mem_filter.mp h).2
  rw [e]
  exact d.start_mixed _

theorem splice_cross (f : Function.Injective ρ)
    (g : w.Spliced J S G ρ N u) (s : w.Passed ρ old pins N u names B v₀ p₀) :
    w.Spliced J S G ρ B v₀ := by
  induction s with
  | init => exact g
  | gap _ e ih =>
    rw [Spliced,w.unpassed_gap e]
    exact ih
  | @one i v t l k h a c e _ r ih =>
    obtain ⟨z,q,y⟩ := w.prefix_same e
    have n : i ∈ w.unpassed ρ (ρ i) := w.unpassed_iff.mpr ⟨a,le_rfl⟩
    have m : ∀ j ∈ w.unpassed ρ (ρ i), j ≠ i → ρ i < ρ j := by
      intro j d h
      exact lt_of_le_of_ne (w.unpassed_iff.mp d).2 (fun b => h (f b.symm))
    simp only [Spliced,plain,z,q,y,written_one,w.unpassed_next f]
    exact Log.Mixed.pass ih n m

theorem splice_finish (d : w.Spliced J S G ρ N u)
    (l : ∀ i, w.guide.active i → ρ i < N) :
    Log.Shows J S G w.dye (writtenSet u.L) u.order := by
  refine Log.Mixed.finish d (eq_empty_iff_forall_notMem.mpr fun i h => ?_)
  obtain ⟨g,b⟩ := w.unpassed_iff.mp h
  exact b.not_gt (l i g)

/-! Deletion at an interrupted rank and insertion at an explicit posting preserve the same ledger used for silent intervals. -/
theorem splice_drop (f : Function.Injective ρ)
    (d : w.Spliced J S G ρ (ρ i₁) u) (a : w.guide.active i₁) :
    w.Spliced J S (Log.releaseAt ((J,G),i₁.val)) ρ (ρ i₁+1) u := by
  rw [Spliced,w.unpassed_next f]
  exact Log.Mixed.drop d (w.unpassed_iff.mpr ⟨a,le_rfl⟩)

def appendOrder (J : ℕ) (G : Log.Book) (next : ℕ) (i : Fin n) :=
  Log.placeAt ((J,G),next,i.val,w.dye i)

theorem splice_append (d : w.Spliced J S G ρ N u) (l : ¬u.L.used i₁)
    (r : i₁ ∉ w.unpassed ρ N) (m : G.1.2 < OrderTree.limit J) (a : w.peel.Tops) :
    ∃ T, w.Spliced J T (w.appendOrder J G u.next i₁) ρ N (u.addAt w.afterHubs i₁ a) ∧
      Log.placeCost ((J,G),u.next,i₁.val,w.dye i₁) + prepay J T ≤
        2*perInsert J + prepay J S := by
  obtain ⟨T,h,z⟩ := Log.Mixed.append d (fun t => l ((mem_filter.mp t).2)) r m
  refine ⟨T,?_,?_⟩
  · simp only [Spliced,Delayed.Desk.addAt,written_one]
    exact h
  have e := Log.access_le J
  dsimp only [Log.placeCost]
  omega

end NR53.Front.Look
