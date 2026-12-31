import NR53.BundleWatchDirectory

/-! At the final grant, only nonempty adjacency lists can produce new notifications. No indirect relay or light-axis fan is needed. -/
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

def Listed (n : ℕ) (Q : Reserve.Index) (ids : Ids) :=
  ∀ i : Fin n, 0 < Reserve.degree Q (i.val+1) → occurs ids i.val

theorem close_ready (e : Output π₀ x d) (a : w.Ranks ρ rₐ)
    (q : w.Account d β Set.univ u zₐ b V) (r : u.Done w.afterHubs (w.eligible ρ Z₀ n))
    (m : Reserve.Allows (Set.univ : Set (Fin n)) Y₀)
    (z : Listed n zₐ.1.2 ids) (r_b : Mem ℕ) :
    w.ReadyNow d β Set.univ u zₐ b V r_b
      (directPass zₐ (policy n x β Y₀) r_b (fun _ => false) ids) := by
  have y := w.at_direct (zₐ:=zₐ) e q.toBuffer m r_b (fun _ => false) ids
  refine ⟨q,y.verified,?_⟩
  intro i _ l
  rcases (w.last_rank (β:=β) (Z:=Z₀) a i).mp (Set.mem_univ _) with p|p
  · exact fun j _ _ v t => False.elim (r.2 i p j ⟨_,_,v,t⟩)
  have v := w.still_day a p
  have g := w.stationary e q.toBuffer v.le
  have t : indirect (setup x n β) (fun _ => false) i.val ≠ true :=
    fun b => by have := ((w.indirect_iff _).mp b).1; omega
  intro h k x b d
  apply y.here i (Set.mem_univ _) l _ t h k x b d
  apply z
  rcases b with ⟨_,rfl⟩|⟨j,l,_,rfl⟩
  · exact degree_pos (g.base (by rw [axis_dot];exact d))
  exact degree_pos (g.used j l (by rw [axis_dot];exact d))

theorem final_watch (a : w.Ranks ρ rₐ) (s : w.Watches (w.eligible ρ Z₀ n) u sₐ) :
    w.Watches Set.univ u sₐ := by
  intro v
  refine ⟨(s v).unique,?_,?_⟩
  · intro i h
    obtain ⟨j,⟨_,y⟩,rfl⟩ := (s v).inside i h
    exact ⟨j,⟨Set.mem_univ _,y⟩,rfl⟩
  rintro i ⟨_,m,h⟩
  rcases (w.last_rank (β:=0) (Z:=Z₀) a i).mp (Set.mem_univ _) with q|q
  · exact (s v).required i ⟨q,m,h⟩
  have := w.still_day a q
  omega

end NR53.Front.Look
