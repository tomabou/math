import NR53.SilentReadOffice
import NR53.SpliceDeskSuffix

/-! Removing the old leaf advances the old file boundary. Naming the first new representative closes the same explicit rank. -/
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
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}

def withdraw (p : Tablet F) (i : ℕ) : Tablet F :=
  (((p.1.1.1,Log.releaseAt (p.1.1,i)),p.1.2),p.2)

def setName (p : Tablet F) (i t : ℕ) : Tablet F :=
  (p.1,(p.2.1.1,p.2.1.2.1,store p.2.1.2.2 i t),p.2.2)

theorem house_drop (h : w.Houses ρ (ρ i₁) (ρ i₁) names u S k p)
    (f : Function.Injective ρ) (a : w.guide.active i₁) :
    w.Houses ρ (ρ i₁) (ρ i₁+1) names u S k (withdraw p i₁.val) :=
  ⟨h.frontier,w.splice_drop f h.mixed a,h.slips,h.heads,h.labels,h.directory⟩

theorem house_named (h : w.Houses ρ (ρ i₁) (ρ i₁+1) names u S k p)
    (f : Function.Injective ρ) (a : t ≠ 0) :
    w.Houses ρ (ρ i₁+1) (ρ i₁+1) (store names (i₁.val+2) t) u S k
      (setName p i₁.val t) :=
  ⟨h.frontier,h.mixed,h.slips,h.heads,w.label_mark f h.labels a,w.file_mark h.directory t⟩

end NR53.Front.Look
