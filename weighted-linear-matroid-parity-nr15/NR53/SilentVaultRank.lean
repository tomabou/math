import NR53.SilentColdFixed
import NR53.SilentCursorNext
import NR53.MergeStopHot

/-! The residual volume only counts the axes that were cold in the old state and whose new part has not widened. -/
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

def coldLeft (u : Delayed.Desk F w.peel.Tops (Fin n)) :=
  #(univ.filter fun i => w.guide.stage.level i ≠ 2 ∧ ¬(u.M (w.afterHubs.ofAxis i)).wide)

theorem cold_start : w.coldLeft (Delayed.Desk.init w.afterHubs) = w.coolAxes.card := by
  simp [coldLeft,coolAxes,Delayed.Desk.init,Hubs.blank]

theorem cold_stop
    (v : Delayed.Good y.res Set.univ w.fixedOld u) :
    y.coolAxes.card ≤ w.coldLeft u := by
  apply card_le_card
  intro i a
  have l := (mem_filter.mp a).2
  exact mem_filter.mpr ⟨mem_univ _,mt (w.grows y i) l,
    fun d => l ((y.guide.hot _).mpr (v.frame.large _ d))⟩

theorem cold_less (v : ∀ i, (u.M (w.afterHubs.ofAxis i)).wide →
    (v₀.M (w.afterHubs.ofAxis i)).wide) : w.coldLeft v₀ ≤ w.coldLeft u :=
  card_le_card fun i e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.1,
    mt (v i) (mem_filter.mp e).2.2⟩

theorem cold_pass (pass : w.Passed ρ old pins N u names B v₀ p₀)
    (fr : Delayed.Frame V u.M u.L u.order) :
    w.coldLeft v₀ ≤ w.coldLeft u := by
  apply w.cold_less
  intro i d
  rwa [w.span_live pass i (fr.touched _ d)]

theorem cold_seed (c : ¬w.opening (w.parts.ofAxis i₁)) (s : w.OrdinaryStart i₁ u v₀ k)
    (fr : Delayed.Frame V u.M u.L u.order) :
    w.coldLeft v₀ ≤ w.coldLeft u := by
  apply w.cold_less
  intro i d
  rwa [w.cell_kept c s i (.inl (fr.touched _ d))]

/-! A rank-independent reserve based on the number of originally cold axes and the two side lists. The only explicit setup debit is on actual candidate and notification counts. -/
def heldAt (β : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) (s : Sides) :=
  (4*w.coldLeft u + sideLen s)*(β+1)

def initialLoad (β : ℕ) (f : LineUp F) :=
  (2*f.2.1.1.1 + f.2.2.1.1.1)*(β+1)

def bucketLoad (n : ℕ) (x : Cabinet F) (β : ℕ) (f : LineUp F) :=
  (4*unscanned (shelf x) n f.2.1.2 + sideLen f.2.2.2)*(β+1)

theorem pool_parts (n : ℕ) (x : Cabinet F) (β : ℕ) (a : Front.Data F) (f : LineUp F) :
    pool n x β (frontOf a f) = initialLoad β f + bucketLoad n x β f := by
  change 2*((f.2.1.1.1 + 2*unscanned (shelf x) n f.2.1.2)*(β+1)) +
    (f.2.2.1.1.1*(β+1) + sideLen f.2.2.2 * (β+1)) = _
  unfold initialLoad bucketLoad
  ring

theorem held_seed (s : Sides) (β : ℕ) (z : w.coldLeft v₀ ≤ w.coldLeft u) :
    w.heldAt β v₀ s ≤ w.heldAt β u s :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ z) _)

/-! Exchange the bucket sum for an exact sum over original coordinates. No bound over all buckets is charged per explicit rank. -/
theorem bins_exact_mask (f : Mem ℕ) (Y : Mem Bool) (m n : ℕ) (h : ∀ i < m, f i < n) :
    unscanned (bins f m) n Y = ∑ i ∈ range m, if Y (f i) then 0 else 1 := by
  induction m with
  | zero => simp [unscanned,bins,NR53.scan,Reserve.nil]
  | succ m ih =>
    rw [sum_range_succ,← ih (fun i e => h i (Nat.lt_succ_of_lt e))]
    have b := h m (lt_add_one _)
    let u := if Y (f m) then 0 else 1
    have v : u = ∑ j ∈ range n, if j = f m then u else 0 := by simp [b]
    change _ = _ + u
    rw [v,unscanned,unscanned,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change (if Y j then 0 else (store (bins f m) (f m) (pushId m (bins f m (f m))) j).1) = _
    by_cases a : j = f m
    · subst j
      rw [store_same]
      cases e : Y (f m) <;> simp [u,e,pushId]
    rw [store_other _ _ a,ite_eq_right a,Nat.add_zero]

theorem by_coordinate (Y : Mem Bool) :
    unscanned (shelf x) n Y =
      ∑ i : Fin n, if Y (Reserve.addr w.afterHubs (w.afterHubs.ofAxis i)) then 0 else 1 := by
  let v := litData (hopBack x).1.1
  have e (i : Fin n) : v.2.1 i.val = Reserve.addr w.afterHubs (w.afterHubs.ofAxis i) :=
    w.next.root.lit.hub i
  have b : ∀ i < n, v.2.1 i < n := fun i h =>
    (e ⟨i,h⟩).symm ▸ (w.afterHubs.hub (w.afterHubs.ofAxis ⟨i,h⟩)).isLt
  change unscanned (bins v.2.1 v.1.1) n Y = _
  rw [show v.1.1 = n from w.next.root.lit.length,bins_exact_mask _ _ _ _ b,
    ← Fin.sum_univ_eq_sum_range (fun i => if Y (v.2.1 i) then 0 else 1)]
  exact sum_congr rfl fun i _ => by rw [e]

/-! Let the initial marks dominate the old wide groups. Only the loss of a cold coordinate can pay for a new bucket scan. -/
theorem mask_point (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (u v : Bool) (h : u = true ↔ a) (k : v = true → b) (l : c → b → a) :
    (if u then 0 else 1) + (if ¬c ∧ ¬b then 1 else 0) ≤
      (if v then 0 else 1) + (if ¬c ∧ ¬a then 1 else 0) := by
  split_ifs <;> first | decide | tauto

theorem mask_balance (a : w.HotFixed u v₀)
    (q : ∀ g, y₁ (Reserve.addr w.afterHubs g) = true ↔ (u.M g).wide)
    (h : ∀ g, y₂ (Reserve.addr w.afterHubs g) = true → (v₀.M g).wide) :
    unscanned (shelf x) n y₁ + w.coldLeft v₀ ≤ unscanned (shelf x) n y₂ + w.coldLeft u := by
  rw [w.by_coordinate,w.by_coordinate]
  simp only [coldLeft,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have r := q (w.afterHubs.ofAxis i)
  have e := h (w.afterHubs.ofAxis i)
  have d := a i
  exact mask_point _ _ _ _ _ r e d

/-! Drop the mask at the end of the local run. The charge can use only the change in the original cold volume and in the side lengths. -/
theorem reset_hold (a : w.HotFixed u v₀)
    (q : ∀ g, f₀.2.1.2 (Reserve.addr w.afterHubs g) = true ↔ (u.M g).wide)
    (h : ∀ g, f₁.2.1.2 (Reserve.addr w.afterHubs g) = true → (v₀.M g).wide)
    (β : ℕ) :
    bucketLoad n x β f₀ + w.heldAt β v₀ f₁.2.2.2 ≤
      bucketLoad n x β f₁ + w.heldAt β u f₀.2.2.2 := by
  have l := w.mask_balance a q h
  unfold bucketLoad heldAt
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem paid_rest (q : w.Resting a₀ h₁ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (a : w.HotFixed u v₃)
    (y : ∀ g, f₀.2.1.2 (Reserve.addr w.afterHubs g) = true ↔ (u.M g).wide) :
    t + w.heldAt β v₃ f₁.2.2.2 + ledgerAt n x β f₀.1.2.1 u.L ≤
      initialLoad β f₀ + w.heldAt β u f₀.2.2.2 + ledgerAt n x β f₁.1.2.1 v₃.L +
      moveDebit β k + changeBill β j₂ := by
  have e : ∀ g, f₁.2.1.2 (Reserve.addr w.afterHubs g) = true → (v₃.M g).wide :=
    q.state.now.pending.stamped
  have d := w.reset_hold a y e β
  have r := w.rest_ledger q
  rw [pool_parts,pool_parts] at r
  omega

/-! The explicit surviving rank contributes one initial candidate, regardless of the size of its old group. -/
theorem survive_ledger
    (z : w.Survived a₀ man d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂ f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (c : ¬w.opening (w.parts.ofAxis i₁)) (q : w.Stops ρ Z₀ (ρ i₁) u b)
    (a : InputOK w.afterHubs a₀) (r : man.1.2.1.2.2.2 = β) :
    t + w.heldAt β v₃ f₃.2 + ledgerAt n x β f₂.1.2.1 u.L ≤
      2*(β+1) + w.heldAt β u f₂.2 + ledgerAt n x β f₃.1.2.1 v₃.L +
      moveDebit β k + changeBill β j₂ := by
  have s := (w.state_at g m V q).1
  have s₀ := z.first.good (w.lift_cut g m s q.done)
  have y (l : w.peel.Tops) :
      (oldStart a₀ man f₂ i₁.val).2.1.2 (Reserve.addr w.afterHubs l) = true ↔ (v₀.M l).wide := by
    change wideMask a₀ man.1.2.1.2.2.2 (oldStart a₀ man f₂ i₁.val).1.1 _ = true ↔ _
    rw [r]
    exact w.wideMask_spec s₀.frame z.house a l
  have d₀ := w.paid_rest z.rest (w.hot_on_entry z g m f c q) y
  have h := w.held_seed f₂.2 β (w.cold_seed c z.start s.frame)
  rw [(w.prefix_same z.start).1] at d₀
  rw [z.result]
  change t + w.heldAt β v₃ f₁.2.2.2 + ledgerAt n x β f₂.1.2.1 u.L ≤
      2*(β+1) + w.heldAt β u f₂.2 + ledgerAt n x β f₁.1.2.1 v₃.L +
      moveDebit β k + changeBill β j₂
  exact d₀.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left h _) _) _) _)

end NR53.Front.Look
