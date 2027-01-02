import NR53.SilentReadOffice

/-! Retain a title even when the choice was previously implicit. Save the winner once and leave all other header slots untouched. -/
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

def sealHeader (s : Strip F) (a : Keys) (d : Reserve.Dir) (v : Union.Links) (j : ℕ) :=
  let r := Reserve.atKey (exposed s a d) j
  Reserve.put (v,d.2) j (r.1,r.2.1,true)

theorem file_join (h : w.Filed ρ N old pins names tips A M d₀ k)
    (r : Tracks w.afterHubs (exposed s₀ pool d₀) M k)
    (fr : Delayed.Sheet V M) (l : (M g₀).live) (m : Hubs.hit M targets g₀)
    (e : @Union.Represents _ (fun a b => Classical.propDecidable (a=b)) _
      (Reserve.addr w.afterHubs) (w.afterHubs.leader (Hubs.merge M g₀ targets)) link) :
    w.Filed ρ N old pins names tips A (Hubs.merge M g₀ targets)
      (sealHeader s₀ pool d₀ link (Reserve.addr w.afterHubs (w.afterHubs.leader M g₀))) k := by
  refine ⟨h.height,e,fun g => ?_⟩
  rw [leader_merge,Hubs.merge,sealHeader,Reserve.put]
  dsimp only
  split
  next y =>
    rw [store_same,r.cells,Described]
    split
    next h => exact (Nat.ne_of_gt l h).elim
    simp [Reserve.title]
  next y =>
    have v : w.afterHubs.leader M g ≠ w.afterHubs.leader M g₀ := by
      intro q
      apply y
      unfold Hubs.hit
      rw [fr.eq q]
      exact m
    rw [store_other _ _ ((Reserve.addr_inj _).ne v)]
    exact h.cells g

end NR53.Front.Look
