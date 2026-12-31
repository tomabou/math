import NR53.SilentBillStrip
import NR53.SilentBillLinear
import NR53.SilentWorkBalance

/-! Between rank boundaries keep two natural-valued accounts. Fees compose exactly, even when the unpassed file shrinks. -/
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

def credited (β : ℕ) (ρ : Fin n → ℕ) (N : ℕ)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (Q : Reserve.Index) :=
  ledgerAt n x β Q u.L + moveDebit β (3*w.rankMass ρ N u)

def Settled (β : ℕ) (ρ : Fin n → ℕ)
    (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) (s : Pause F)
    (B : ℕ) (v : Delayed.Desk F w.peel.Tops (Fin n)) (y : Pause F) (t e c : ℕ) :=
  t + w.locked β v y.2 + w.credited β ρ N u s.1.2.1 ≤
    w.locked β u s.2 + w.credited β ρ B v y.1.2.1 + rankCharge β e c

/-! Aside from the one old rank consumed explicitly, the local steps are paid by the mass of the mixed order and the residual expansion budget. -/
theorem work_after (z : w.Resting a₀ h₁ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (p : Delayed.Good V L w.fixedOld u) (h : w.HotFixed u v₃) :
    k + 3 * #(writtenSet u.L) + w.coldLeft v₃ ≤
      3 * #(writtenSet v₃.L) + w.coldLeft u := by
  have r (v : Delayed.Desk F w.peel.Tops (Fin n)) :
      countIf (unexpanded w.afterHubs (fun i => w.guide.stage.level i = 2) v) = w.coldLeft v := by
    unfold countIf coldLeft
    congr 1
    ext i
    simp only [unexpanded,mem_filter,ne_eq]
  rw [← r v₃,← r u]
  exact (Process.chain w z.history).post_bound (p := fun i => w.guide.stage.level i = 2)
    p (Process.done w z.history) h

theorem work_survived
    (z : w.Survived a₀ man d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂ f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (q : w.Stops ρ Z₀ (ρ i₁) u b) :
    k + 3 * w.rankMass ρ (ρ i₁) u + w.coldLeft v₃ ≤
      3 + 3 * w.rankMass ρ (ρ i₁ + 1) v₃ + w.coldLeft u := by
  have s := (w.state_at g m V q).1
  have d₀ := w.work_after z.rest (z.first.good (w.lift_cut g m s q.done))
      (w.hot_on_entry z g m f c q)
  have l := w.cold_seed c z.start s.frame
  have r := w.unpassed_card f a
  rw [(w.prefix_same z.start).1] at d₀
  unfold rankMass
  omega

/-! Replace the internal logical move count by a charge for a single explicit surviving rank. -/
theorem settle_from_ledger
    (d : t + w.heldAt β v₃ f₃.2 + ledgerAt n x β f₂.1.2.1 u.L ≤
      2*r*(β+1) + w.heldAt β u f₂.2 + ledgerAt n x β f₃.1.2.1 v₃.L +
      moveDebit β k + changeBill β j₂)
    (z : k + 3 * w.rankMass ρ N u + w.coldLeft v₃ ≤
      3*r + 3 * w.rankMass ρ B v₃ + w.coldLeft u) :
    w.Settled β ρ N u f₂ B v₃ f₃ t r j₂ := by
  have h := moveDebit_mono β z
  simp only [moveDebit_add] at h
  unfold Settled locked credited rankCharge
  omega

theorem settle_survived
    (z : w.Survived a₀ man d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂ f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (q : w.Stops ρ Z₀ (ρ i₁) u b) (l : InputOK w.afterHubs a₀) (r : man.1.2.1.2.2.2 = β) :
    w.Settled β ρ (ρ i₁) u f₂ (ρ i₁+1) v₃ f₃ t 1 j₂ :=
  w.settle_from_ledger (k:=k) (w.survive_ledger z g m f c q l r) (w.work_survived z g m f a c q)

/-! The reserve for originally cold axes survives into the next scan. -/
def coldFee (β a : ℕ) := 4*a*(β+1) + moveDebit β a

theorem coldFee_le (β : ℕ) :
    coldFee β w.coolAxes.card ≤ 24*(β+1)^2*n := by
  have h : #w.coolAxes ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  unfold coldFee moveDebit Reserve.overhead
  refine le_trans (b := 24*(β+1)^2*#w.coolAxes) ?_ (Nat.mul_le_mul_left _ h)
  ring_nf
  omega

/-! Only trials can increase the final number of posts beyond the number of old active ranks. -/
theorem written_trials (A : Posted F (Fin n)) :
    #(writtenSet A) ≤ #w.ranksIn + fanWork x.1.1.1.1.1.2 (w.trials A) := by
  have h : writtenSet A ⊆ w.ranksIn ∪ w.trials A := by
    intro i t
    by_cases c : w.guide.active i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,c⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2,c⟩)
  refine (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  unfold fanWork
  have e : #(w.trials A) = ∑ _ ∈ w.trials A, (1 : ℕ) := by simp
  rw [e]
  apply sum_le_sum
  intro i _
  unfold Reserve.count
  split <;> omega

def finalLedger (β d R : ℕ) :=
  2 * (Reserve.overhead β * (3*R + (2*d+2*(3*R))*(β+1)))

theorem ledger_bounded
    (p : More (Reserve.seed x.1.1.1.1.1.2 d) Q (2*orderedCost (setup x n β) A))
    (l : fanWork x.1.1.1.1.1.2 (w.trials A) ≤ 3*ratePairs n x) :
    ledgerAt n x β Q A ≤ finalLedger β d.1 (ratePairs n x) := by
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have e := credit_bound (k:=0) _ p
  rw [w.ordered_trials,show (setup x n β).2.2.2 = β from rfl,
    Nat.mul_zero,Nat.add_zero] at e
  exact e.trans (Nat.add_le_add l (Nat.mul_le_mul_right _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ l) _)))

/-! Explicit local work at a full scan, with the boundary reserves retained for the next scan. -/
section

def scanCharge (β d R e c : ℕ) :=
  (β+1)^2 * (270*R + 20*d + 62*e) + 2*c*(β+1)

theorem scanCharge_ge (β d R e c : ℕ) :
    finalLedger β d R + moveDebit β (9*R) + rankCharge β e c ≤ scanCharge β d R e c := by
  unfold scanCharge finalLedger rankCharge moveDebit Reserve.overhead changeBill
  ring_nf
  omega

include y in
theorem scan_credit
    (g : Ranked w.guide ρ) (z : w.Timetable ρ Z₀)
    (l : w.Entire ρ Z₀ n u v₃ b k)
    (p : More (Reserve.seed x.1.1.1.1.1.2 d) Q (2*orderedCost (setup x n β) v₃.L)) :
    w.credited β ρ n v₃ Q ≤
      finalLedger β d.1 (ratePairs n x) + moveDebit β (9*ratePairs n x) +
      moveDebit β (3 * #w.ranksIn) := by
  have t := w.scan_payment g z y l
  have v := w.written_trials v₃.L
  have r := w.ledger_bounded p (by omega)
  have s : 3 * #(writtenSet v₃.L) ≤ 9 * ratePairs n x + 3 * #w.ranksIn := by omega
  rw [credited,w.rankMass_end l.last,Nat.add_assoc,← moveDebit_add]
  exact Nat.add_le_add r (moveDebit_mono _ s)

end

end NR53.Front.Look
