import NR53.BundleRestEnd
import NR53.BundleLapName
import NR53.KestrelPath
import NR53.SilentCursorNext

/-! Combine the initial-name charge with the actual compressed route and credit for subsequent insertions. -/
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

theorem branch_charge
    (q : w.Traversed a₀ (priorMap man f₂ i) b₀ ρ N B names d β L V u v₃
      (unmarked a₀ man.1.2.1 f₂ i) f₁ S T₁ b t j k j₂) (ℓ : ℕ) :
    let H := pauseHeight f₂
    priorCost a₀ man f₂ i ℓ t j + prepay H T₁ ≤
      (t+2)*explicitRate man.1.2.1.2.2.2 man.1.1.1 H ℓ + prepay H S := by
  have e := Traversed.fee w q ℓ
  change lineTime (priorMap man f₂ i) (oldStart a₀ man f₂ i) ℓ t j + 1 +
      prepay (lineHeight (oldStart a₀ man f₂ i)) T₁ ≤ (t+1)*(lineRate (priorMap man f₂ i)
      (oldStart a₀ man f₂ i) ℓ + 2*perInsert (lineHeight (oldStart a₀ man f₂ i))) +
      prepay (lineHeight (oldStart a₀ man f₂ i)) S at e
  rw [start_height] at e
  have r : lineRate (priorMap man f₂ i) (oldStart a₀ man f₂ i) ℓ =
      man.1.2.1.2.2.2 + (access (pauseHeight f₂) + (ℓ+1)) + access man.1.1.1 := by
    unfold lineRate perTest lengthFee
    rw [show (oldStart a₀ man f₂ i).1.1.1.1.1 = _ from start_height ..]
    rfl
  dsimp only
  have m : toll man.1.2.1.2.2.2 f₂.1.1 ≤
      explicitRate man.1.2.1.2.2.2 man.1.1.1 (pauseHeight f₂) ℓ := by
    unfold toll explicitRate pauseHeight
    omega
  rw [r] at e
  unfold priorCost
  rw [show t+2=t+1+1 from rfl,Nat.add_mul (t+1),Nat.one_mul]
  unfold explicitRate at m ⊢
  omega

/-! Recover the logical start, all postings and exact end from a physical branch. -/
structure Processed (a : Front.Data F) (m : Manual F) (h : Bundle.Directory) (d : Alarm.Record)
    (β : ℕ) (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) (names : Mem ℕ)
    (i : Fin n) (V : w.afterHubs.Resolution) (S T : Finset ℕ)
    (s y : Pause F) (u v z : Delayed.Desk F w.peel.Tops (Fin n))
    (b r k t j c : ℕ) : Prop where
  logical : ∃ q f, w.Survived a m d β ρ Z names i V S T (shown h s) (shown h y)
      u v z b r k q j c f ∧ Saves h β s.2 y.2 t q
  organized : Organized h y.2
  filtered : Head.Filtered s.2 y.2
  notes : Notes s.1.1 y.1.1 (t+1)

theorem branch_record
    (a : w.OrdinaryStart i₁ u v₀ k₂)
    (b' : w.UsesMemo (oldRead f₂.1.1.2.1.1.1) f₂.1.1.2.1.1.2 names i₁ u v₀)
    (l : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀ k₂)
    (e : w.afterHubs.permits v₀.M i₁)
    (h : w.Houses ρ (ρ i₁) (ρ i₁+1) names v₀ S β (oldStart a₀ man f₂ i₁.val).1.1)
    (q : w.Traversed a₀ (priorMap man f₂ i₁.val) b₀ ρ (ρ i₁) (ρ i₁+1) names d β
       (w.eligible ρ Z₀ (ρ i₁+1)) V v₀ v₃ (unmarked a₀ man.1.2.1 f₂ i₁.val) f₁
       S T₁ (b+k₂) t j k j₂)
    (z : f₃ = oldOutput a₀ man f₂ i₁.val f₁) :
    w.Processed a₀ man b₀ d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂ := by
  let m := priorMap man f₂ i₁.val
  let f := unmarked a₀ man.1.2.1 f₂ i₁.val
  obtain ⟨i,y,s⟩ := q.logical
  obtain ⟨r,path,_⟩ := q.run
  have d₀ : displayAt a₀ m b₀ f f = oldStart a₀ man (shown b₀ f₂) i₁.val :=
    mark_start a₀ m (shown b₀ f₂) i₁.val
  rw [d₀] at y
  rw [z]
  exact ⟨⟨i,displayAt a₀ m b₀ f f₁,⟨a,b',l,e,h,y,rfl⟩,s⟩,q.organized,path.filtered,
    prior_notes (m:=man) (v:=f₂) (i:=i₁.val) path⟩

/-! Physical pointer retreat costs are covered by the list lengths even when whole groups disappear. -/
section
open Reserve.Head

theorem processed_stamps {ptr : Head.Pointers}
    (z : w.Processed a₀ man b₀ d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (q : w.Stamps u f₂.2 ptr) (p : w.Stops ρ Z₀ (ρ i₁) u b) :
    let p := pullBack f₂.2 f₃.2 ptr
    w.Stamps v₃ f₃.2 p ∧ credit f₃.2 p ≤ credit f₂.2 ptr := by
  obtain ⟨time,last,y,_⟩ := z.logical
  have a := w.lift_cut g m (w.state_at g m V p).1 p.done
  have c := y.first.trans (Process.chain w y.rest.history)
  exact ⟨w.shift_stamps q z.filtered a c,pull_credit z.filtered _⟩

end

end NR53.Front.Look
