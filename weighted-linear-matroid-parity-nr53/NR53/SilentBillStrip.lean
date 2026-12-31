import NR53.SilentVaultRank
import NR53.SilentWorkBalance

/-! A silent pass replaces one unpassed rank by one post. Track the sum without truncated subtractions. -/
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
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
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
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}

def rankMass (ρ : Fin n → ℕ) (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) :=
  #(w.unpassed ρ N) + #(writtenSet u.L)

theorem unpassed_card (f : Function.Injective ρ) (a : w.guide.active i₁) :
    #(w.unpassed ρ (ρ i₁+1)) + 1 = #(w.unpassed ρ (ρ i₁)) := by
  rw [w.unpassed_next f]
  exact card_erase_add_one (w.unpassed_iff.mpr ⟨a,le_rfl⟩)

theorem span_mass (f : Function.Injective ρ)
    (p : w.Passed ρ old pins N u names B v₀ p₀)
    (s : Delayed.Good V (w.eligible ρ Z₀ N) w.fixedOld u) :
    w.rankMass ρ B v₀ = w.rankMass ρ N u := by
  simp only [rankMass,unpassed,ranksIn,writtenSet,filter_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have l := w.span_le p
  have q : v₀.L.used i ↔ (w.guide.active i ∧ N ≤ ρ i ∧ ρ i < B) ∨ u.L.used i := by
    simpa only [Stretch,mem_filter,mem_univ,true_and] using (w.span_values f p i).1
  by_cases a : w.guide.active i
  · by_cases d : N ≤ ρ i
    · have j : ¬u.L.used i := fun e => d.not_gt ((s.inArea e).2 a)
      rcases lt_or_ge (ρ i) B with h|h
      · simp [q,a,j,d,h,h.not_ge]
      simp [q,a,j,d,h,h.not_gt]
    have e : ¬B ≤ ρ i := fun h => d (l.trans h)
    simp [q,a,d,e]
  simp [q,a]

theorem rankMass_start (ρ : Fin n → ℕ) :
    w.rankMass ρ 0 (Delayed.Desk.init w.afterHubs) = #w.ranksIn := by
  have a : writtenSet (Delayed.Desk.init w.afterHubs).L = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun i g => (mem_filter.mp g).2
  simp [rankMass,unpassed,a]

theorem rankMass_end (r : ∀ i, w.guide.active i → ρ i < n) (u : Delayed.Desk F w.peel.Tops (Fin n)) :
    w.rankMass ρ n u = #(writtenSet u.L) := by
  have a : w.unpassed ρ n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i e
    obtain ⟨h,t⟩ := w.unpassed_iff.mp e
    exact (r i h).not_ge t
  rw [rankMass,a,card_empty,zero_add]

end NR53.Front.Look
