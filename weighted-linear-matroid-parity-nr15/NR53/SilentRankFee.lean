import NR53.SilentSheetRoll

/-! Bind the common old order and numerical inputs once. Add the initial lookup cost to the amortized line bound. -/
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

def manual (x : Cabinet F) (n β J : ℕ) (G : Log.Book) (base : Mem ℕ) : Manual F :=
  (((J,G),shiftSource x n β),shelf x,base)

def pauseHeight (f : Pause F) := f.1.1.1.1.1

def spaceLeft (n b : ℕ) (f : Pause F) :=
  f.1.1.1.1.2.1.2 + (3*n-b) < OrderTree.limit (pauseHeight f)

def explicitRate (β J H ℓ : ℕ) :=
  β + (access H+(ℓ+1)) + access J + 2 * perInsert H

theorem start_height (a : Front.Data F) (m : Manual F) (f : Pause F) (i : ℕ) :
    lineHeight (oldStart a m f i) = pauseHeight f :=
  (seed_grant a m.1.2.1 f.1.1 i).2.1

/-! Tracking the physical capacity, tip map, old passive coordinates and immutable source indices across a rank. -/
def oldOutput (a : Front.Data F) (m : Manual F) (y : Pause F) (i : ℕ) (f' : LineUp F) :=
  renameOutput a m.1.2 f' y.1.1.1.2.1 i

def sameCatalog (s y : Pause F) :=
  pauseHeight y = pauseHeight s ∧ y.1.1.2.1.1 = s.1.1.2.1.1 ∧
    y.1.1.2.1.2.1 = s.1.1.2.1.2.1

theorem prior_preserved
    (q : w.Resting a₀ (priorMap man f₂ i) ρ N B names d β L V u v₃
      (oldStart a₀ man f₂ i) f₁ S T₁ (b+k₂) t j k j₂)
    (cap : spaceLeft n b f₂) :
    let y := oldOutput a₀ man f₂ i f₁
    sameCatalog f₂ y ∧ spaceLeft n (b+k₂+k) y := by
  obtain ⟨l,r,_⟩ := q.run
  have e : f₁.1.1.2.1 = f₂.1.1.2.1 :=
    r.labels.1.trans (seed_grant a₀ man.1.2.1 f₂.1.1 i).2.2
  have a := congrArg Prod.fst e
  have g := congrArg (fun y : Keys => y.2.1) e
  have u : lineHeight f₁ = pauseHeight f₂ := q.height.trans (start_height ..)
  have y := w.rest_space q
    (seed_space a₀ man.1.2.1 f₂.1.2 f₂.2 i k₂ cap)
  exact ⟨⟨u,a,g⟩,y⟩

/-! The local certificate retains the start and all physical costs separately, since later accounting uses the old group and the actual postings. -/
structure Survived (a : Front.Data F) (m : Manual F) (d : Alarm.Record)
    (β : ℕ) (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) (names : Mem ℕ)
    (i : Fin n) (V : w.afterHubs.Resolution) (S T : Finset ℕ)
    (s y : Pause F) (u v z : Delayed.Desk F w.peel.Tops (Fin n))
    (b r k t j c : ℕ) (f : LineUp F) : Prop where
  start : w.OrdinaryStart i u v r
  uses : w.UsesMemo (oldRead s.1.1.2.1.1.1) s.1.1.2.1.1.2 names i u v
  first : Delayed.Chain w.afterHubs (w.eligible ρ Z (ρ i+1)) w.fixedOld u v r
  issued : w.afterHubs.permits v.M i
  house : w.Houses ρ (ρ i) (ρ i+1) names v S β (oldStart a m s i.val).1.1
  rest : w.Resting a (priorMap m s i.val) ρ (ρ i) (ρ i+1) names d β
    (w.eligible ρ Z (ρ i+1)) V v z (oldStart a m s i.val) f S T (b+r) t j k c
  result : y = oldOutput a m s i.val f

theorem Survived.closed
    (z : w.Survived a₀ man d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂ f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (idx : w.Ranks ρ rₐ)
    (a' : InputOK w.afterHubs a₀) (s : w.ShiftsCorrect (shiftsOf man.1.2))
    (l : w.AtRest d β ρ Z₀ (ρ i₁) u b V S names a₀ J G f₂) :
    ∃ names', w.AtRest d β ρ Z₀ (ρ i₁+1) v₃ (b+k₂+k) V T₁ names'
      a₀ man.1.1.1 man.1.1.2 f₃ := by
  rw [z.result,oldOutput,l.house.frontier]
  exact ⟨_,w.rest_named g m f a idx s a' l.labels l.stop z.first z.rest⟩

end NR53.Front.Look
