import NR53.SilentSpanAccount
import NR53.SilentPostRank
import NR53.LadderLaneShifts
import NR53.WaitSpanStable

/-! Recover the chosen passive coordinate and its old parent using two distinct name maps. The parent is strictly before the current cut. -/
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

section
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}

def activateAt (a : Front.Data F) (c : Reserve.Config F) (p : Tablet F) (i : ℕ) :=
  let d := hiddenTitle p.1 p.2.1 (stageKey c i)
  if (Reserve.card (asOffice a p) c.2.2.2 i).2.1 = 0 then awakenAt a p d.1 d.2.1 else p

theorem material_read (h : w.Houses ρ N B names u S k p)
    (e : w.Material ρ N (oldRead p.2.1.1.1) p.2.1.1.2 names i₁ m') :
    let d := hiddenTitle p.1 p.2.1 (w.guide.stage.pin i₁).val
    d.1 = m'.pin.val ∧ d.2.1 = m'.time := by
  have q := w.label_read h.labels h.mixed e.2.2.1 p.1.2.2
  rw [← h.frontier] at q
  dsimp only [hiddenTitle]
  rw [e.1,e.2.1]
  exact ⟨rfl,q⟩

theorem activate_unchanged (a : Front.Data F) (c : Reserve.Config F) (p : Tablet F)
    (i : ℕ) : (activateAt a c p i).1 = p.1 ∧ (activateAt a c p i).2.1 = p.2.1 := by
  unfold activateAt
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

/-! After a direct start the only new posting obligation is the chosen principal axis. The opposite lists need no traversal. -/
theorem watch_start (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (p : w.afterHubs.permits v₀.M i₁) (r : w.OrdinaryStart i₁ u v₀ k)
    (h : w.Watches (w.eligible ρ Z₀ (ρ i₁)) u sₐ) :
    w.Watches (w.eligible ρ Z₀ (ρ i₁+1)) v₀ sₐ := by
  intro b
  refine ⟨(h b).unique,?_,?_⟩
  · intro i g
    obtain ⟨a,⟨⟨⟨k,l,u,e⟩,m⟩,a₀⟩,rfl⟩ := (h b).inside i g
    exact ⟨a,⟨⟨⟨k,l,Nat.lt_succ_of_lt u,e⟩,fun t => Nat.lt_succ_of_lt (m t)⟩,a₀⟩,rfl⟩
  intro i g t
  have l := w.late_subset (Z₀:=Z₀) f c p r b (mem_filter.mpr ⟨mem_univ i,g,t⟩)
  exact (h b).required i (mem_filter.mp l).2.1 (mem_filter.mp l).2.2

def singletonLine (p : Tablet F) (m : Log.Marks) (i : ℕ) (e : Mem Bool) (s : Sides) :
    LineUp F := ((p,m),(pushId i Reserve.nil,e),Reserve.silent,s)

theorem sole_pending (e : ∀ g, Y (Reserve.addr w.afterHubs g) = true → (v₀.M g).wide)
    (a : Waiting w.afterHubs L v₀ i₁) :
    Pending w.afterHubs v₀.M (openSet L v₀.L) (pushId i₁.val Reserve.nil,Y) := by
  refine ⟨e,?_⟩
  rintro i ⟨v,u⟩ c
  exact .inl (occurs_push.mpr (.inr (congrArg Fin.val (a _ v c u).symm)))

theorem sole_complete (d : Dormant w.afterHubs L v₀) (r : Mem ℕ) :
    CompleteAt w.afterHubs L w.fixedOld r v₀ Reserve.silent :=
  fun i h _ z t y j q => False.elim (d i h z ⟨t,y,j,q⟩)

/-! A singleton candidate and an empty inbox satisfy the ready invariant, with any sound mark set for already wide groups. -/
theorem solo_running (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (q : w.Account d β (w.eligible ρ Z₀ (ρ i₁)) u zₐ b V)
    (end₀ : u.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁)))
    (s : w.Watches (w.eligible ρ Z₀ (ρ i₁)) u sₐ)
    (h : w.Houses ρ (ρ i₁) (ρ i₁+1) names v₀ S β p)
    (a : InputOK w.afterHubs a₀)
    (start : w.OrdinaryStart i₁ u v₀ k)
    (path : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀ k)
    (permit : w.afterHubs.permits v₀.M i₁)
    (ready : Waiting w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) v₀ i₁)
    (asleep : Dormant w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) v₀)
    (e : ∀ g, Y (Reserve.addr w.afterHubs g) = true → (v₀.M g).wide)
    (r : Mem ℕ) (board : PriorityTree.Board) :
    w.Running d β (w.eligible ρ Z₀ (ρ i₁+1)) v₀
      (frontOf a₀ (singletonLine p (zₐ.1.2,board) i₁.val Y sₐ)) (b+k) V r := by
  have g₀ := w.lift_cut g m q.good end₀
  have h₀ := path.good g₀
  have l := (w.prefix_same start).1
  have d₀ := w.as_office h₀.frame h a
  refine ⟨⟨⟨⟨⟨q.reached.trans (path.mono (Set.subset_univ _)),d₀,?_,?_⟩,
    w.sole_pending e ready⟩,h₀,?_⟩,.nil,w.sole_complete asleep r⟩,w.watch_start f c permit start s⟩
  · rw [l];exact q.ready
  · rw [l];exact q.lists
  have h₁ := path.bound g₀
  have h₂ := q.bound
  omega

/-! Reading the compact header suffices to decide whether to wake a surviving part. In the dormant case identify the exact first contact fixed by the mathematical rule. -/
theorem start_house (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : w.Stops ρ Z₀ (ρ i₁) u b)
    (r : w.Memorized ρ base (oldRead p.2.1.1.1)) (q : w.Indexed (oldRead p.2.1.1.1) p.2.1.1.2)
    (h : w.Houses ρ (ρ i₁) (ρ i₁) names u S β p)
    (b₀ : InputOK w.afterHubs a₀) (fr : Delayed.Frame V u.M u.L u.order)
    (y : w.OrdinaryStart i₁ u v₀ k)
    (f : w.UsesMemo (oldRead p.2.1.1.1) p.2.1.1.2 names i₁ u v₀)
    (l : w.afterHubs.permits v₀.M i₁) :
    w.Houses ρ (ρ i₁) (ρ i₁) names v₀ S β (activateAt a₀ (setup x n β) p i₁.val) := by
  have d := (w.as_office fr h b₀).card_eq i₁
  dsimp only [activateAt]
  rw [w.lane_head,show (setup x n β).2.2.2 = β from rfl,d]
  rcases y with ⟨_,rfl,o⟩|⟨_,z,j,t,v,e,_,w₀,rfl⟩
  · rw [ite_eq_right (show (Reserve.title (v₀.M (w.afterHubs.ofAxis i₁))).2.1 ≠ 0 from Nat.ne_of_gt o)]
    exact h
  have eq := w.same_child c e
  have y := w.cell_start g r q (w.cut_dead g m s) a c f l z rfl
  have z' : ¬(u.M (w.afterHubs.ofAxis j)).live := by rwa [eq]
  have hh := w.material_read h y
  dsimp only [Delayed.Desk.wakeAt] at hh
  rw [← eq,wake_here] at hh
  rw [ite_eq_left (show (Reserve.title (u.M (w.afterHubs.ofAxis i₁))).2.1 = 0 from Nat.eq_zero_of_not_pos z),hh.1,hh.2]
  exact w.house_wake h b₀ fr z' w₀

end

/-! Subtract the purely mathematical move counter from the ledger. Invisible passages add no credit to this adjusted ledger. -/
def ledgerAt (n : ℕ) (x : Cabinet F) (β : ℕ) (Q : Reserve.Index) (A : Posted F (Fin n)) :=
  2 * (Reserve.overhead β * creditAt (setup x n β) Q A 0)

def moveDebit (β k : ℕ) := 2 * (Reserve.overhead β * (2*k*(β+1)))

theorem earn_split (n : ℕ) (x : Cabinet F) (β : ℕ) (y : Foyer F)
    (A : Posted F (Fin n)) (b : ℕ) :
    earnings n x β y A b = ledgerAt n x β y.1.1.2 A + moveDebit β b := by
  unfold earnings ledgerAt spentSoFar moveDebit creditAt setup
  dsimp only
  ring

theorem span_volume (inj : Function.Injective ρ)
    (pass : w.Passed ρ old pins N u names B v₀ p₀) (c : w.Clear ρ Z₀ Q u N B) :
    volume Q (issued v₀.L) = volume Q (issued u.L) := by
  symm
  apply sum_subset
  · exact fun i h => issued_mem.mpr (((w.span_values inj pass i).1).mpr (.inr (issued_mem.mp h)))
  intro i h k
  exact (c i ((((w.span_values inj pass i).1).mp (issued_mem.mp h)).resolve_right
    (mt issued_mem.mpr k))).2.1

theorem span_ledger (inj : Function.Injective ρ)
    (pass : w.Passed ρ old pins N u names B v₀ p₀) (c : w.Clear ρ Z₀ Q u N B) (β : ℕ) :
    ledgerAt n x β Q v₀.L = ledgerAt n x β Q u.L := by
  unfold ledgerAt creditAt
  rw [w.span_volume inj pass c,w.span_ordered inj pass]

theorem rest_ledger
    (q : w.Resting a₀ h₁ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂) :
    t + pool n x β (frontOf a₀ f₁) + ledgerAt n x β f₀.1.2.1 u.L ≤
      pool n x β (frontOf a₀ f₀) + ledgerAt n x β f₁.1.2.1 v₃.L +
      moveDebit β k + changeBill β j₂ := by
  have y := q.bill
  have h : moveDebit β (b+k) = moveDebit β b + moveDebit β k := by unfold moveDebit; ring
  rw [earn_split,earn_split,h] at y
  change t + _ + (ledgerAt n x β f₀.1.2.1 u.L + moveDebit β b) ≤
    _ + (ledgerAt n x β f₁.1.2.1 v₃.L + _) + _ at y
  omega

/-! Freeze the membership test at the start of a cut. Its meaning on group indices follows from the directory representation. -/
section
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}

def wideMask (a : Front.Data F) (k : ℕ) (p : Tablet F) : Mem Bool :=
  fun i => (Reserve.card (asOffice a p) k i).2.2

theorem wideMask_spec (fr : Delayed.Frame V u.M u.L u.order)
    (h : w.Houses ρ N B names u S β p) (a : InputOK w.afterHubs a₀)
    (g : w.peel.Tops) :
    wideMask a₀ β p (Reserve.addr w.afterHubs g) = true ↔ (u.M g).wide := by
  have e := (w.as_office fr h a).wide_iff (w.afterHubs.hub g)
  rw [w.afterHubs.own] at e
  exact e

theorem old_excluded (ρ : Fin n → ℕ) (Z₀ : Fin n → Finset w.peel.Free) (B : ℕ) :
    ∀ i ∈ w.eligible ρ Z₀ B, i ∉ w.unpassed ρ B := by
  intro i e f
  obtain ⟨a,b⟩ := mem_filter.mp f
  exact (Nat.not_lt.mpr b) (e.2 (mem_filter.mp a).2)

def seedDesk (a : Front.Data F) (c : Reserve.Config F) (p : Tablet F) (i : ℕ) :=
  withdraw (activateAt a c p i) i

theorem seed_grant (a : Front.Data F) (c : Reserve.Config F) (p : Tablet F) (i : ℕ) :
    (seedDesk a c p i).1.1.2.1.2 = p.1.1.2.1.2 ∧
    (seedDesk a c p i).1.1.1 = p.1.1.1 ∧ (seedDesk a c p i).2.1 = p.2.1 := by
  obtain ⟨d,l⟩ := activate_unchanged a c p i
  exact ⟨congrArg (fun s => s.1.2.1.2) d,congrArg (fun s => s.1.1) d,l⟩

end

end NR53.Front.Look
