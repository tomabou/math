import NR53.JayManual
import NR53.SilentCloseTotal
import NR53.BundleLapSimulate
import NR53.BundleLapBound

/-! Use the number of actual order operations when charging for the order tree. -/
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
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}

set_option maxHeartbeats 900000 in
theorem counted_rest (packetFiles : w.Docket) (e : Output π₀ x d)
    (h : Log.Shows J S' G σ w.ranksIn ρ)
    (a : Reserve.Allows L (applies (setup x n β) cert))
    (a₀' : InputOK w.afterHubs a₀) (l : ∀ i ∈ L, i ∉ w.unpassed ρ B)
    (q : w.Running d β L u (frontOf a₀ f₀) b V
      (priorityOf a₀ (packetFiles.settingsAt β J G cert base)))
    (h₀ : w.Houses ρ N B names u S β f₀.1.1)
    (g : w.InLine J G f₀)
    (m₀ : f₀.1.1.1.1.2.1.2 + (3*n-b) < OrderTree.limit (lineHeight f₀)) :
    ∃ v f' T t j k c, w.Resting a₀ (packetFiles.settingsAt β J G cert base) ρ N B names
      d β L V u v f₀ f' S T b t j k c ∧
      ∃ i, March a₀ (packetFiles.settingsAt β J G cert base) f₀ f' i t j ∧
        i ≤ limitAt a₀ (packetFiles.settingsAt β J G cert base) f₀ d.1 ∧
        j + prepay (lineHeight f₀) T ≤ i * (2*perInsert (lineHeight f₀)) + prepay (lineHeight f₀) S := by
  obtain ⟨v,y,p',T,t,j,i,k,c,path,hist,end₀,place,_,height,slots,keep,bill⟩ :=
    w.travel_to_rest packetFiles e a a₀' l q h₀ rfl m₀
  obtain ⟨z,run,marks,rfl,rfl⟩ :=
    w.realize_travel packetFiles (β:=β) (cert:=cert) (base:=base) h path g rfl rfl
  have u₀ := w.travel_bound path
  have cap := w.public_limit (Y₀:=applies (setup x n β) cert) end₀ hist bill
  have empty := u₀.2
  simp only [busy,Bool.not_eq_false',Bool.and_eq_true,decide_eq_true_eq] at empty
  exact ⟨v,z,T,t,j,k,c,⟨⟨i,run,u₀.1.trans cap⟩,hist,end₀,empty,place,marks,height,slots,
    keep.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ u₀.1) _),bill⟩,i,run,u₀.1.trans cap,keep⟩

/-! The compressed loop and the original trace share the exact same marks, agenda, name table, and emitted postings. -/
def displayAt (a : Front.Data F) (h : Splice.Settings F) (b : Bundle.Directory)
    (f z : LineUp F) :=
  overlay (readFlags a h f.1.1) (Bundle.virtual b z)

def shown (b : Bundle.Directory) (s : Pause F) : Pause F :=
  (s.1,Bundle.contents b s.2)

structure Traversed (a : Front.Data F) (h : Splice.Settings F) (D₀ : Bundle.Directory)
    (ρ : Fin n → ℕ) (N B : ℕ) (names : Mem ℕ)
    (d : Alarm.Record) (β : ℕ) (L : Set (Fin n)) (V : w.afterHubs.Resolution)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (f f' : LineUp F) (S T : Finset ℕ)
    (b t j k c : ℕ) : Prop where
  run : ∃ i, Bundle.Route a D₀ h f.1.1 f f' i t j ∧ i ≤ maxTrips a h f d.1
  organized : Organized D₀ f'.2.2.2
  kept : j + prepay (lineHeight f) T ≤ t * (2*perInsert (lineHeight f)) + prepay (lineHeight f) S
  logical : ∃ q, w.Resting a h ρ N B names d β L V u v
    (displayAt a h D₀ f f) (displayAt a h D₀ f f') S T b q j k c ∧ Saves D₀ β f.2.2.2 f'.2.2.2 t q

theorem Traversed.fee (r : w.Traversed a₀ h₁ b₀ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (ℓ : ℕ) :
    lineTime h₁ f₀ ℓ t j + 1 + prepay (lineHeight f₀) T₁ ≤
      (t+1)*(lineRate h₁ f₀ ℓ + 2*perInsert (lineHeight f₀)) + prepay (lineHeight f₀) S := by
  have z := r.kept
  have h := line_pos h₁ f₀ ℓ
  unfold lineTime
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  omega

/-! Obtain the compressed implementation directly from a legitimate rank boundary and a physically indexed side list. -/
set_option maxHeartbeats 1100000 in
theorem traverse (packetFiles : w.Docket) (e : Output π₀ x d)
    (h : Log.Shows J S' G σ w.ranksIn ρ)
    (a : Reserve.Allows L (applies (setup x n β) cert))
    (a₀' : InputOK w.afterHubs a₀) (l : ∀ i ∈ L, i ∉ w.unpassed ρ B)
    (q : let h₁ := packetFiles.settingsAt β J G cert base
         w.Running d β L u (frontOf a₀ (displayAt a₀ h₁ b₀ f₀ f₀)) b V (priorityOf a₀ h₁))
    (h₀ : w.Houses ρ N B names u S β f₀.1.1)
    (g : w.InLine J G f₀)
    (t₀ : Together a₀ b₀) (o : Organized b₀ f₀.2.2.2) (k₀ : 1 ≤ β)
    (m₀ : f₀.1.1.1.1.2.1.2 + (3*n-b) < OrderTree.limit (lineHeight f₀)) :
    ∃ v f' T t j k c, w.Traversed a₀ (packetFiles.settingsAt β J G cert base) b₀ ρ N B names
      d β L V u v f₀ f' S T b t j k c := by
  let h₁ := packetFiles.settingsAt β J G cert base
  let y := displayAt a₀ h₁ b₀ f₀ f₀
  dsimp only at q
  obtain ⟨v,z,T,t,j,k,c,stop,i,run,cap,keep⟩ :=
    w.counted_rest packetFiles (f₀:=y) e h a a₀' l q h₀ g m₀
  obtain ⟨f,r,path,p,u₀,s⟩ := physical_march (h:=h₁) (f'':=f₀) (p:=f₀.1.1) t₀ k₀ run o rfl
  have y₀ : sideLen (Bundle.contents b₀ f₀.2.2.2) ≤ 2*h₁.1.2.2.2.1 := Watches.length w q.watch
  have m : i ≤ maxTrips a₀ h₁ f₀ d.1 := cap.trans (trips_le a₀ h₁ f₀ _ y₀)
  refine ⟨v,f,T,r,j,k,c,⟨i,path,m⟩,u₀,
    keep.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ path.size) _),t,?_,s⟩
  rw [show displayAt a₀ h₁ b₀ f₀ f = z from p]
  exact stop

end NR53.Front.Look
