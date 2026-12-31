import NR53.BundleWatchDirectory

/-! At an opening, precisely one whole old part becomes available, and its old pivot is the only active axis. -/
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
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}

theorem opening_only (a : w.guide.active i₁) (h : w.opening (w.parts.ofAxis i₁))
    (e : w.parts.ofAxis j₁ = w.parts.ofAxis i₁) (t : w.guide.active j₁) :
    j₁ = i₁ :=
  w.sole_cold (by rw [w.shortening _ h];decide) a t e

theorem opening_new (ρ : Fin n → ℕ) (a : w.guide.active i₁) (h : w.opening (w.parts.ofAxis i₁))
    (e : w.parts.ofAxis j₁ = w.parts.ofAxis i₁) : w.BeforePart ρ (ρ i₁) j₁ := by
  rintro ⟨k,m,u,y⟩
  rw [w.opening_only a h (y.trans e) m] at u
  exact lt_irrefl _ u

theorem opening_iff (f : Function.Injective ρ) (a : w.guide.active i₁)
    (h : w.opening (w.parts.ofAxis i₁)) (i : Fin n) :
    i ∈ w.eligible ρ Z₀ (ρ i₁+1) ↔
      i ∈ w.eligible ρ Z₀ (ρ i₁) ∨ w.parts.ofAxis i = w.parts.ofAxis i₁ := by
  constructor
  · rintro ⟨⟨k,m,u,y⟩,t⟩
    by_cases eq : w.parts.ofAxis i = w.parts.ofAxis i₁
    · exact .inr eq
    left
    exact ⟨⟨k,m,lt_of_le_of_ne (Nat.le_of_lt_succ u) (fun x => eq (y.symm.trans (congrArg _ (f x)))),y⟩,
      fun j => lt_of_le_of_ne (Nat.le_of_lt_succ (t j)) (fun x => eq (congrArg _ (f x)))⟩
  rintro (e|e)
  · exact w.eligible_grow (Nat.le_succ _) e
  exact ⟨⟨i₁,a,lt_add_one _,e.symm⟩,fun j => by rw [w.opening_only a h e j];exact lt_add_one _⟩

theorem opening_bin (f : Function.Injective ρ) (a : w.guide.active i₁)
    (h : w.opening (w.parts.ofAxis i₁)) (u : w.Ranks ρ rₐ) (i : Fin n) :
    occurs (rankBin x n β rₐ (ρ i₁)) i.val ↔ w.parts.ofAxis i = w.parts.ofAxis i₁ := by
  have e := (u i₁ a).2
  have y := w.day_iff (Z:=fun _ => ∅) u e.le i β
  have g := w.day_iff (Z:=fun _ => ∅) u e i β
  rw [at_rank]
  constructor
  · intro l
    exact ((w.opening_iff f a h _).mp (g.mp (by omega))).resolve_left (fun z => by
      have := y.mpr z
      omega)
  intro l
  have s := g.mpr ((w.opening_iff f a h _).mpr (.inr l))
  have t : ¬clockOf (setup x n β) rₐ i.val < ρ i₁ :=
    fun z => w.opening_new ρ a h l (y.mp z).1
  omega

end NR53.Front.Look
