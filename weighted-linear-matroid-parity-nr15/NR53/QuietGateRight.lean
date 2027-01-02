import NR53.GateNextRead
import NR53.QuietJumpCount

/-! Exact nonempty side flags avoid materializing a rank-sized set of marks for the passive watch lists. -/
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

def attention (Q : Reserve.Index) :=
  w.ranksIn.filter fun i => w.opening (w.parts.ofAxis i) ∨ 0 < Reserve.degree Q (i.val+1)

def awaits (L : Set (Fin n)) (u : Delayed.Desk F w.peel.Tops (Fin n)) (s : Bool) :=
  decide (0 < #(sleeping w.afterHubs (w.lateSet L (!s)) u))

def borders (L : Set (Fin n)) (u : Delayed.Desk F w.peel.Tops (Fin n)) (Q : Reserve.Index) :=
  Log.blocked w.ranksIn (w.attention Q) w.dye (w.awaits L u true) (w.awaits L u false)

theorem border_iff :
    i₁ ∈ w.borders L u Q ↔ w.guide.active i₁ ∧
      (w.opening (w.parts.ofAxis i₁) ∨ 0 < Reserve.degree Q (i₁.val+1) ∨ 0 < w.stillLate L u i₁) := by
  rw [borders,Log.blocked_iff]
  simp only [attention,ranksIn,mem_filter,mem_univ,true_and]
  rw [show (if w.dye i₁ then w.awaits L u true else w.awaits L u false) =
    w.awaits L u (w.dye i₁) by cases w.dye i₁ <;> rfl]
  simp only [awaits,decide_eq_true_eq,stillLate]
  tauto

def gate (J : ℕ) (G : Log.Book) (M : PriorityTree.Board) (α : ℕ)
    (L : Set (Fin n)) (u : Delayed.Desk F w.peel.Tops (Fin n)) : Log.Gate :=
  ((J,G),M,α,w.awaits L u true,w.awaits L u false)

/-! Every axis strictly before the obstruction is a legitimate unmarked step. The program chooses the endpoint itself. -/
theorem border_clear
    (v : Log.StopsAt J G w.ranksIn (w.borders (w.eligible ρ Z₀ N) u Q) ρ N n B ω) :
    w.Clear ρ Z₀ Q u N B := by
  intro i h
  obtain ⟨_,a,l,z⟩ := mem_filter.mp h
  have y : i ∉ w.borders (w.eligible ρ Z₀ N) u Q :=
    fun e => z.not_ge (v.2.2.2.1 _ e l)
  rw [w.border_iff] at y
  simpa only [not_or,not_lt,nonpos_iff_eq_zero] using
    (show ¬(w.opening (w.parts.ofAxis i) ∨ 0 < Reserve.degree Q (i.val+1) ∨
        0 < w.stillLate (w.eligible ρ Z₀ N) u i) from fun r => y ⟨a,r⟩)

theorem next_gate (t : Log.Shows J S G w.dye w.ranksIn ρ)
    (q : Log.blocksAt J G (w.attention Q) M)
    (l : Log.Cut J G w.ranksIn ρ N α)
    (a : N ≤ n) (g : ∀ i, w.guide.active i → ρ i < n) :
    ∃ r, Log.StopsAt J G w.ranksIn (w.borders (w.eligible ρ Z₀ N) u Q) ρ N n r
      (Log.halt (w.gate J G M α (w.eligible ρ Z₀ N) u)) :=
  t.first_block q (filter_subset _ _) l a
    (fun i h => g i (mem_filter.mp h).2) _ _

end NR53.Front.Look
