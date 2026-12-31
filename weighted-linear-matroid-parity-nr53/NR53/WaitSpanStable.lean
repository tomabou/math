import NR53.WatchHeadSeek
import NR53.WatchHeadPair
import NR53.QuietGateRight

/-! Monotone cells and sets of allowed axes keep both watch lists and their cursors valid throughout a silent passage. -/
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
open Reserve.Head
variable {s₂ : Sides} {a₂ a₃ : Pointers} {z₂ : Queue F}

def Stamps (u : Delayed.Desk F w.peel.Tops (Fin n)) (s : Sides) (a : Pointers) :=
  ∀ b, Stamped w.afterHubs u (sideAt s b) (pointer a b)

theorem watches_span (f : Function.Injective ρ) (e : w.Passed ρ old pins N u names B v₀ p₀)
    (j : w.Watches (w.eligible ρ Z₀ N) u s₂) (y : w.Stamps u s₂ a₂) :
    w.Watches (w.eligible ρ Z₀ B) v₀ s₂ ∧ w.Stamps v₀ s₂ a₂ := by
  induction e with
  | init => exact ⟨j,y⟩
  | gap _ g ih => rw [w.hole_agree g]; exact ih
  | one _ _ c r _ p ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨fun b => ?_,fun b => ?_⟩
    · refine ⟨(v b).unique,?_,?_⟩
      · intro i g
        obtain ⟨a,⟨⟨⟨k,l,u,e⟩,m⟩,a₀⟩,rfl⟩ := (v b).inside i g
        exact ⟨a,⟨⟨⟨k,l,Nat.lt_succ_of_lt u,e⟩,fun t => Nat.lt_succ_of_lt (m t)⟩,a₀⟩,rfl⟩
      · intro i g t
        have l := w.late_subset (Z₀:=Z₀) f c p r b (mem_filter.mpr ⟨mem_univ i,g,t⟩)
        exact (v b).required i (mem_filter.mp l).2.1 (mem_filter.mp l).2.2
    apply (h b).forward
    rcases r with ⟨_,rfl,_⟩ | ⟨_,m,j₀,t,x,y₀,_,_,rfl⟩
    · exact fun _ => id
    exact wake_mono (by rw [w.same_child c y₀];exact m)

end NR53.Front.Look
