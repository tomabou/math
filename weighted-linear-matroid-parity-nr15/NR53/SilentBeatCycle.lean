import NR53.SilentOfferSubmit
import NR53.LadderServe
import NR53.JayFile
import NR53.LadderInteraction

/-! The abstract service account uses no fields of the newly allocated office. Replacing the office preserves every queue obligation. -/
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

section
variable {pool : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}

def install (a : Front.Data F) (p : Tablet F) (z : Reserve.Queue F) : Reserve.Queue F :=
  ((asOffice a p,z.1.2),z.2)

theorem install_ok (h : w.Houses ρ N B names u S k p) (a : InputOK w.afterHubs a₀)
    (g : Delayed.Good V L w.fixedOld u) (q : w.Queued d k L u zₐ b) :
    w.Queued d k L u (install a₀ p zₐ) b :=
  ⟨⟨q.reached,w.as_office g.frame h a,q.ready,q.lists⟩,q.pending⟩

inductive Offering (a : Front.Data F) (p : Tablet F) (z : Reserve.Queue F)
    (h : Reserve.Policy F) : Tablet F → Reserve.Queue F → ℕ → ℕ → Prop where
  | skip : permit z h ≠ true →
    Offering a p z h p (z.1,rest z h) (popFee z h) 0
  | send {s : Station F} {e : Ids} {t : ℕ} {p' : Tablet F} {i : Fin n} :
    permit z h = true → Reserve.target z = i.val → s.2 = allowEntry h.1 z.1.2 i.val →
    Transmission a p s.2 h.1.2.2.2 i.val (w.dye i) (rest z h).1 t p' e →
    Offering a p z h p' (s,e,(rest z h).2) (popFee z h + receipt h.1 s i.val t)
      (Log.placeCost (insertion p i.val (w.dye i)))

/-! Perform late-side tests directly against the new compact table. All potential differences use the same agenda as the logical reply. -/
section
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}

theorem offer_notified (packetFiles : w.Docket) (e : Output π₀ x d)
    (h₀ : w.Houses ρ N B names v₃ S β p') (a₀' : InputOK w.afterHubs a₀) (a : Reserve.Allows L Y₀)
    (q : w.Running d β L u yₐ b V r_b)
    (h : w.Serves d β L (packetFiles.policyAt β Y₀) u v₃ yₐ.1 z_b b b' t) :
    let p := packetFiles.policyAt β Y₀
    let z := install a₀ p' z_b
    let y : Foyer F := (z,signalAfter p r_b yₐ z)
    ∃ r c, b' = b + r ∧ w.Interaction L r_b u v₃ r c ∧
      w.Running d β L v₃ y b' V r_b ∧
      extraSide p yₐ + holding β y.2.1 y.2.2 ≤
        holding β yₐ.2.1 yₐ.2.2 + t + changeBill β c := by
  obtain ⟨r,rfl,c⟩ := h.path
  have v₃₀ := c.bound q.now.good
  have k := q.now.bound
  have m : w.Account d β L v₃ (install a₀ p' z_b) (b+r) V :=
    ⟨w.install_ok h₀ a₀' (c.good q.now.good) h.result,c.good q.now.good,by omega⟩
  have v₃₁ := Watches.forward w q.watch q.now.good c
  simp only [signalAfter,extraSide]
  cases h.change with
  | skip l =>
    have j : r = 0 := by omega
    subst r
    simp only [ite_eq_right l]
    exact ⟨0,0,rfl,.skip,⟨⟨m,q.now.sound,q.now.complete⟩,v₃₁⟩,by omega⟩
  | @post i _ l j y n₀ f =>
    have s := h.act.degree_cost l
    rw [j] at s
    obtain ⟨a₀,b₀,k₀⟩ := w.signals_size e a q.now m v₃₁ c n₀ s
    simp only [ite_eq_left l,j]
    exact ⟨r,_,rfl,.issue c y n₀ f,⟨a₀,b₀⟩,k₀⟩

/-! When the issue queue is empty, the first valid incoming contact changes only the directory. The recorded first pin suffices. -/
section
variable {j₂ : ℕ}

def refill (a : Front.Data F) (p : Tablet F) (z : Reserve.Queue F) (k : ℕ) (l : Inbox) :=
  if Reserve.dormant z k (peek l.1) then awakenAt a p (firstPin l).1 (firstPin l).2 else p

theorem refill_fixed (a : Front.Data F) (p : Tablet F) (z : Reserve.Queue F) (k : ℕ)
    (l : Inbox) : (refill a p z k l).1 = p.1 := by
  unfold refill
  split <;> rfl

theorem refill_ring (h₀ : w.Houses ρ N B names u S β p') (a₀' : InputOK w.afterHubs a₀)
    (q : w.ReadyNow d β L u zₐ b V r_b uₐ) (e : 0 < uₐ.1.1) :
    ∃ v₃ t, w.Ping L r_b u v₃ t ∧
      w.Houses ρ N B names v₃ S β (refill a₀ p' zₐ β uₐ) ∧
      w.ReadyNow d β L v₃ (ringAt zₐ β uₐ) (b+t) V r_b (Reserve.later uₐ) ∧
      stock n x β (ringAt zₐ β uₐ) + spentSoFar n x β zₐ.1 u.L b ≤
        stock n x β zₐ + spentSoFar n x β (ringAt zₐ β uₐ).1 v₃.L (b+t) := by
  by_cases h : Reserve.dormant zₐ β (peek uₐ.1) = true
  case neg =>
    rw [ringAt,refill,ite_eq_right h,ite_eq_right h]
    exact ⟨u,0,.skip,h₀,⟨q.toAccount,q.sound.later e,q.complete.discard e q.state h⟩,le_rfl⟩
  obtain ⟨i,l,a,m,g,v₃,y,z,p⟩ := Reserve.priority q.sound q.complete q.good.frame.toBook
    (peek_mem e) q.state h
  have r : w.Entry L u i (firstPin uₐ).2 z := ⟨l,a,v₃,p⟩
  have k : w.Ping L r_b u (u.wakeAt w.afterHubs i (firstPin uₐ).2 z) 1 := .take r y
  obtain ⟨u',t⟩ := w.arouse_at q.toAccount r
  rw [ringAt,refill,ite_eq_left h,ite_eq_left h,show (firstPin uₐ).1 = i.val from g.symm]
  refine ⟨_,1,k,w.house_wake h₀ a₀' q.good.frame v₃ p,⟨u', (q.sound.later e).more (Ping.chain w k) (Set.Subset.refl _),
    q.complete.wake e m v₃ (q.good.frame.pos p.issued)⟩,?_⟩
  exact le_trans (Nat.add_le_add_right (Nat.le_add_left ..) _) t

theorem install_now (h₀ : w.Houses ρ N B names u S β p') (a₀' : InputOK w.afterHubs a₀)
    (q : w.ReadyNow d β L u zₐ b V r_b uₐ) :
    w.ReadyNow d β L u (install a₀ p' zₐ) b V r_b uₐ :=
  ⟨⟨w.install_ok h₀ a₀' q.good q.toQueued,q.good,q.bound⟩,q.sound,q.complete⟩

end

end

/-! Each successful service is a single posting with its real incoming expansion and outgoing notifications. Discards leave the table untouched. -/
theorem offer (e : Output π₀ x d) (h : w.Supplies L k pₐ)
    (q : w.Queued d k L u zₐ b) (g₀ : Delayed.Good V L w.fixedOld u)
    (h₀ : w.Houses ρ N B names u S k p) (a₀' : InputOK w.afterHubs a₀)
    (eq : zₐ.1.1 = asOffice a₀ p) (l : ∀ i ∈ L, i ∉ w.unpassed ρ B)
    (m₀ : p.1.1.2.1.2 < OrderTree.limit p.1.1.1) (m : 0 < zₐ.2.1.1) :
    ∃ v z' b' t p' T j, w.Serves d k L pₐ u v zₐ z' b b' t ∧
      w.Offering a₀ p zₐ pₐ p' z' t j ∧ w.Houses ρ N B names v T k p' ∧
      j + prepay p.1.1.1 T ≤ 2*perInsert p.1.1.1 + prepay p.1.1.1 S := by
  by_cases v₀ : permit zₐ pₐ = true
  case neg =>
    exact ⟨_,_,_,_,_,S,_,w.stale h q m v₀,.skip v₀,h₀,by omega⟩
  have r : Implements w.afterHubs zₐ.1.1 pₐ.1.2.2.2 u := by rw [h.roles];exact q.state
  obtain ⟨i,u₀,a,p₀,c⟩ := (permit_iff (w₀:=zₐ) (p₀:=pₐ) r h.mask).mp v₀
  have q₀ : w.Buffer d k u (asOffice a₀ p,zₐ.1.2) b := by rw [← eq];exact q.toBuffer
  obtain ⟨v,p',T,o,Q',t,d₂,j,y,f,g,same,tr,h',cost⟩ :=
    w.send_submit e h₀ a₀' q₀ g₀ a p₀ c (l i a) m₀ (rest zₐ pₐ).1
  let s : Station F := (o,Q')
  have z : Replied pₐ.1 zₐ.1 (Reserve.target zₐ) (rest zₐ pₐ).1 s d₂ t := by
    rw [u₀,h.roles]
    rw [← eq] at y
    exact y
  obtain ⟨r₀,r₁,b₀,l'⟩ := j.path
  refine ⟨v,(s,d₂,(rest zₐ pₐ).2),b+(t+1),_,p',T,_,⟨⟨r₀,b₀,l'⟩,Or.inl (by omega),
    .post v₀ u₀ c g same,.send v₀ z,⟨j.result,?_⟩,?_⟩,?_,h',cost⟩
  · exact send_ok (p₀:=pₐ) (w₀:=zₐ) r h.groups m q.pending i u₀ s g f
  · have a₁ := reserve_reply r m (by rw [h.roles];rfl) z
    have a₂ := Nat.mul_le_mul_left (Reserve.overhead k) j.paid
    rw [Nat.mul_add] at a₂
    rw [u₀,h.roles, show (setup x n k).2.2.2=k from rfl] at a₁
    rw [u₀,h.roles]
    simp only [spentSoFar]
    exact (Nat.add_le_add_right a₁ _).trans (by
      rw [Nat.add_assoc,add_comm (Reserve.overhead k * receipt _ _ _ _)]
      exact Nat.add_le_add_left a₂ _)
  · rw [u₀]
    exact .send v₀ u₀ (by rw [h.roles];exact y.1) (by rw [h.roles];exact tr)

/-! The permanent handle count grows by at most the increase in the number of mathematical moves. Invalidated candidates allocate nothing. -/
section
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}

theorem offer_slots (act : w.Offering a₀ p zₐ pₐ p' z_b t j)
    (move : w.Serves d k L pₐ u v₃ zₐ z_b b (b+r₀) t) :
    p'.1.1.1 = p.1.1.1 ∧ p'.1.1.2.1.2 ≤ p.1.1.2.1.2 + r₀ := by
  cases act with
  | skip => exact ⟨rfl,Nat.le_add_right ..⟩
  | send yes _ _ tr =>
    have pos : 0 < r₀ := by
      rcases move.progress with y|⟨rfl,_⟩
      · omega
      cases move.change with
      | skip h => exact False.elim (h yes)
      | post _ _ h add => exact False.elim (h ((add _).mpr (.inl rfl)))
    obtain ⟨_,v,_,stairs,_,rfl,_⟩ := tr
    change v.1.1.1 = _ ∧ v.1.1.2.1.2+1 ≤ _
    rw [stairs.fixed.1]
    exact ⟨rfl,Nat.add_le_add_left pos _⟩

theorem offer_positive (act : w.Offering a₀ p zₐ pₐ p' z_b t j) : 1 ≤ t := by
  have h : 1 ≤ popFee zₐ pₐ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  cases act
  · exact h
  exact h.trans (Nat.le_add_right ..)

end

end

/-! A controller step exposes its charge for scanning the sides and the separate charge for updates to the rank file. -/
section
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

def refillResult (a : Front.Data F) (p : Tablet F) (k : ℕ) (y : Foyer F) : Foyer F :=
  (install a (refill a p y.1 k y.2.1) (ringAt y.1 k y.2.1),Reserve.later y.2.1,y.2.2)

def offerResult (a : Front.Data F) (p' : Tablet F) (z : Reserve.Queue F)
    (h : Policy F) (r : Mem ℕ) (y : Foyer F) : Foyer F :=
  (install a p' z,signalAfter h r y (install a p' z))

inductive CycleStep (a : Front.Data F) (h : Policy F) (r : Mem ℕ)
    (p : Tablet F) (y : Foyer F) : Tablet F → Foyer F → ℕ → ℕ → Prop where
  | ring : y.1.2.1.1 = 0 → 0 < y.2.1.1.1 →
    CycleStep a h r p y (refill a p y.1 h.1.2.2.2 y.2.1)
      (refillResult a p h.1.2.2.2 y) (h.1.2.2.2+1) 0
  | next {p' : Tablet F} {z : Reserve.Queue F} {t j : ℕ} : 0 < y.1.2.1.1 →
    w.Offering a p y.1 h p' z t j →
    CycleStep a h r p y p' (offerResult a p' z h r y) (t+extraSide h y) j

theorem cycle_positive (e : w.CycleStep a₀ pₐ r_b p yₐ p' y_b t j) :
    1 ≤ t ∧ busy yₐ = true ∧ y_b.1.1.1 = asOffice a₀ p' := by
  cases e with
  | ring h g => exact ⟨Nat.succ_pos _,by simp [busy,h,g.ne'],rfl⟩
  | next h k => exact ⟨(w.offer_positive k).trans (Nat.le_add_right ..),by simp [busy,h.ne'],rfl⟩

structure CycleTick (a : Front.Data F) (ρ : Fin n → ℕ) (N B : ℕ) (names : Mem ℕ)
    (d : Alarm.Record) (β : ℕ) (L : Set (Fin n)) (V : w.afterHubs.Resolution)
    (h : Policy F) (r : Mem ℕ) (u v : Delayed.Desk F w.peel.Tops (Fin n))
    (p p' : Tablet F) (S T : Finset ℕ) (y y' : Foyer F) (b t j k c : ℕ) : Prop where
  run : w.CycleStep a h r p y p' y' t j
  action : w.Interaction L r u v k c
  result : w.Running d β L v y' (b+k) V r
  place : w.Houses ρ N B names v T β p'
  height : p'.1.1.1 = p.1.1.1
  slots : p'.1.1.2.1.2 ≤ p.1.1.2.1.2 + k
  kept : j + prepay p.1.1.1 T ≤ 2*perInsert p.1.1.1 + prepay p.1.1.1 S
  bill : t + pool n x β y' + earnings n x β y u.L b ≤
    pool n x β y + earnings n x β y' v.L (b+k) + changeBill β c

end

end NR53.Front.Look
