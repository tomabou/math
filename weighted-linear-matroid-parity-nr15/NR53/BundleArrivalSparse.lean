import NR53.BundleRestEnd
import NR53.BundleBriefLine

/-! On an activated agenda only newly charged events and newly visited buckets contribute to the compressed fee. -/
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

theorem traverse_ledger
    (r : w.Traversed a₀ h₁ b₀ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (a : w.HotFixed u v₃)
    (m : ∀ g, (displayAt a₀ h₁ b₀ f₀ f₀).2.1.2 (Reserve.addr w.afterHubs g) = true ↔
        (u.M g).wide) :
    t + listing β f₁.2.2.2 + 2*(4*w.coldLeft v₃*(β+1) + ledgerAt n x β f₀.1.2.1 u.L) ≤
      listing β f₀.2.2.2 + 2*(initialLoad β f₀ + 4*w.coldLeft u*(β+1) +
        ledgerAt n x β f₁.1.2.1 v₃.L + moveDebit β k + changeBill β j₂) := by
  obtain ⟨i,y,o⟩ := r.logical
  have g := w.paid_rest y a m
  have e (v : Delayed.Desk F w.peel.Tops (Fin n)) (s : Sides) :
      w.heldAt β v s = 4*w.coldLeft v*(β+1) + listing β s := Nat.add_mul _ _ _
  rw [e,e] at g
  change i + (4*w.coldLeft v₃*(β+1) + listing β (Bundle.contents b₀ f₁.2.2.2)) +
      ledgerAt n x β f₀.1.2.1 u.L ≤ initialLoad β f₀ +
      (4*w.coldLeft u*(β+1) + listing β (Bundle.contents b₀ f₀.2.2.2)) +
      ledgerAt n x β f₁.1.2.1 v₃.L + moveDebit β k + changeBill β j₂ at g
  unfold Saves at o
  omega

/-! Opening and final grants are paid by the short batch and the change in unused names. Initial agendas have no pending posts. -/
section
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}

theorem settle_batch
    (r : w.Traversed a₀ h₁ b₀ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (q : Delayed.Good V L w.fixedOld u)
    (a : w.HotFixed u v₃)
    (m : ∀ g, (displayAt a₀ h₁ b₀ f₀ f₀).2.1.2 (Reserve.addr w.afterHubs g) = true ↔
        (u.M g).wide)
    (h : #(w.unpassed ρ N) ≤ #(w.unpassed ρ B)+1)
    (p : f₀.1.2.1 = f₂.1.2.1) (p' : f₁.1.2.1 = f₃.1.2.1)
    (s : f₁.2.2.2 = f₃.2)
    (j₀ : sideLen f₀.2.2.2 ≤ sideLen f₂.2 + 2*i)
    (l : initialLoad β f₀ ≤ (2*i)*(β+1)) :
    w.Amortized β ρ N u f₂ B v₃ f₃ t (2*i+1) j₂ := by
  have c := w.traverse_ledger r a m
  obtain ⟨_,z,_⟩ := r.logical
  have d₀ := w.work_after z q a
  have y : k + 3 * w.rankMass ρ N u + w.coldLeft v₃ ≤
      3*(2*i+1) + 3 * w.rankMass ρ B v₃ + w.coldLeft u := by
    unfold rankMass
    omega
  have e := moveDebit_mono β y
  simp only [moveDebit_add] at e
  have g : listing β f₀.2.2.2 ≤ listing β f₂.2 + (2*i)*(β+1) := by
    unfold listing
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ j₀
  rw [p,p',s] at c
  unfold Amortized credited coldFee rankCharge
  rw [Nat.mul_add 2 (2*i) 1,Nat.add_mul, Nat.mul_assoc 2 (2*i) (β+1)]
  omega

/-! One billing lemma covers both opening and terminal calls without using the full uncompressed list length. -/
theorem sparse_bill
    (r : w.Traversed a₀ h₁ b₀ ρ N B names d β L V u v₃
      (sparseLine p f₂.1.2 uₐ sₐ) f₁ S T₁ b t j k j₂)
    (q : Delayed.Good V L w.fixedOld u)
    (a : w.HotFixed u v₃)
    (y : w.Houses ρ N B names u S β p)
    (v : InputOK w.afterHubs a₀) (e : h₁.1.2.2.2.2 = β)
    (h : #(w.unpassed ρ N) ≤ #(w.unpassed ρ B)+1)
    (p' : f₁.1.2.1 = f₃.1.2.1) (s : f₁.2.2.2 = f₃.2)
    (j₀ : sideLen sₐ ≤ sideLen f₂.2 + 2*i)
    (l : uₐ.1.1 ≤ 2*i) :
    w.Amortized β ρ N u f₂ B v₃ f₃ t (2*i+1) j₂ := by
  apply w.settle_batch r q a _ h rfl p' s j₀
  · change (2*0 + uₐ.1.1)*(β+1) ≤ _
    rw [Nat.mul_zero,Nat.zero_add]
    exact Nat.mul_le_mul_right _ l
  intro g
  change (wideMask a₀ h₁.1.2.2.2.2 p (Reserve.addr w.afterHubs g) || false) = true ↔ _
  rw [Bool.or_false,e]
  exact w.wideMask_spec q.frame y v g

theorem open_length (a : Front.Data F) (h : Splice.Settings F) (p : Tablet F)
    (Q : Reserve.Index) (Y : Mem Bool) (d : Ids) :
    (openingMail a h p Q Y d).1.1 ≤ 2*d.1 := notify_length .. 

theorem final_length (a : Front.Data F) (h : Splice.Settings F) (p : Tablet F)
    (Q : Reserve.Index) (d : Ids) : (finalMail a h p Q d).1.1 ≤ 2*d.1 := by
  have v := (delivered (priorityOf a h) Reserve.silent d
    (Reserve.entryAt (unloaded a h.1.2.2.2.2 p Q) (rulesOf h) (fun _ => false))).2
  change (finalMail a h p Q d).1.1 ≤ 0 + d.1 at v
  omega

end

end NR53.Front.Look
