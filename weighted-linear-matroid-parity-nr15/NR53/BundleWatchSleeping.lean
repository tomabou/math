import NR53.BundleWatchDirectory
import NR53.BundleFlagsKeep

/-! Dormancy is an existential test, so the physical pointer needs only the child hubs. -/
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
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}

def represented (n : ℕ) (s : Reserve.Shelf) : Set (Fin n) := {i | hit s i.val}

theorem Roster.watching (r : w.Roster b₀) (o : Organized b₀ sₐ)
    (e : Bundle.Indexed sₐ) (u : Delayed.Desk F w.peel.Tops (Fin n)) (v : Bool) :
    Watching w.afterHubs (represented n (sideAt sₐ v)) u (sideAt sₐ v) := by
  refine ⟨e v,?_,fun _ m _ => m⟩
  intro i h
  obtain ⟨j,rfl,_⟩ := r.inside w o v i h
  exact ⟨_,h,rfl⟩

theorem Roster.sleeping_iff (r : w.Roster b₀) (o : Organized b₀ sₐ)
    (a : w.Watches L u (Bundle.contents b₀ sₐ)) (v : Bool) :
    0 < #(sleeping w.afterHubs (represented n (sideAt sₐ v)) u) ↔
      0 < #(sleeping w.afterHubs (w.lateSet L v) u) := by
  rw [card_pos,card_pos]
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨_,m,y⟩ := mem_filter.mp g
    obtain ⟨p,z,h⟩ := r.inside w o v j.val m
    obtain ⟨q,l,t⟩ := (a v).inside _ h
    have hq : q = p := Fin.ext t
    subst p
    rw [← show w.childHub q = j from Fin.ext z,childHub,w.afterHubs.own] at y
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,l,y⟩⟩
  rintro ⟨j,g⟩
  obtain ⟨_,m,y⟩ := mem_filter.mp g
  have h := ((r.hit_iff w (sₐ:=sₐ) v j).mp ((a v).required j m y)).1
  refine ⟨w.childHub j,mem_filter.mpr ⟨mem_univ _,h,?_⟩⟩
  rwa [childHub,w.afterHubs.own]

/-! A child-level search of the two pointers emits exactly the same bits to the ranked tree. -/
theorem notice_heads (r : w.Roster b₀) (o : Organized b₀ sₐ) (e : Bundle.Indexed sₐ)
    (a : w.Watches L u (Bundle.contents b₀ sₐ))
    (b : w.Stamps u sₐ ptr) (h : Implements w.afterHubs (asOffice a₀ p) k u)
    (J : ℕ) (G : Log.Book) (M : PriorityTree.Board) (α : ℕ) :
    let q := Head.choose asleep (switchInput J G M α a₀ k p sₐ ptr)
    q.2 = Log.halt (w.gate J G M α L u) ∧ w.Stamps u sₐ q.1 := by
  let z : Reserve.Queue F := ((asOffice a₀ p,default),default)
  let y := Head.shifted (Reserve.dormant z k) sₐ ptr
  have g (v : Bool) : Stamped w.afterHubs u (sideAt sₐ v) (pointer y v) ∧
      (pointer y v < (sideAt sₐ v).1.1 ↔ 0 < #(sleeping w.afterHubs (w.lateSet L v) u)) := by
    unfold y
    rw [pointer_shift,← r.sleeping_iff w o a v]
    exact Head.settled (r.watching w o e u v) (b v) (h.dormant_iff (w₀:=z))
  have d (v : Bool) : decide (pointer y v < (sideAt sₐ v).1.1) =
        decide (0 < #(sleeping w.afterHubs (w.lateSet L v) u)) := decide_eq_decide.mpr (g v).2
  refine ⟨?_,fun v => (g v).1⟩
  exact congrArg Log.halt (congrArg (fun z => ((J,G),M,α,z)) (congrArg₂ Prod.mk (d false) (d true)))

theorem stamps_span (e : w.Passed ρ old pins N u names B v₀ p₀)
    (y : w.Stamps u sₐ ptr) : w.Stamps v₀ sₐ ptr := by
  induction e with
  | init => exact y
  | gap _ _ ih => exact ih
  | one _ _ c r _ p ih =>
    intro b
    apply (ih b).forward
    rcases r with ⟨_,rfl,_⟩ | ⟨_,m,j₀,t,x,y₀,_,_,rfl⟩
    · exact fun _ => id
    exact wake_mono (by rw [w.same_child c y₀];exact m)

theorem watches_forward (f : Function.Injective ρ) (e : w.Passed ρ old pins N u names B v₀ p₀)
    (j : w.Watches (w.eligible ρ Z₀ N) u sₐ) : w.Watches (w.eligible ρ Z₀ B) v₀ sₐ :=
  (w.watches_span (a₂:=(0,0)) f e j (by intro b; cases b <;> exact Head.initial ..)).1

end NR53.Front.Look
