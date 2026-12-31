import NR53.SilentBeatCycle
import NR53.SilentBeatDepth
import NR53.SilentBridgeStep
import NR53.SilentLoopMarch
import NR53.SilentLoopBudget
import NR53.LadderRun

/-! The two nonterminal cases preserve the compact representation, with admission driven solely by the ready queue. -/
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

theorem cycle_control (packetFiles : w.Docket) (e : Output π₀ x d) (a : Reserve.Allows L Y₀)
    (q : w.Running d β L u yₐ b V r_b) (g₀ : busy yₐ = true)
    (h₀ : w.Houses ρ N B names u S β p) (a₀' : InputOK w.afterHubs a₀)
    (eq : yₐ.1.1.1 = asOffice a₀ p) (l : ∀ i ∈ L, i ∉ w.unpassed ρ B)
    (m₀ : p.1.1.2.1.2 < OrderTree.limit p.1.1.1) :
    ∃ v y p' T t j k c, w.CycleTick a₀ ρ N B names d β L V (packetFiles.policyAt β Y₀) r_b
      u v p p' S T yₐ y b t j k c := by
  let pol := packetFiles.policyAt β Y₀
  by_cases h : yₐ.1.2.1.1 = 0
  · have h' : 0 < yₐ.2.1.1.1 := by
      simpa [busy,h,Nat.pos_iff_ne_zero] using g₀
    obtain ⟨v,t,m,g,z,y⟩ := w.refill_ring h₀ a₀' q.now h'
    have f := refill_fixed a₀ p yₐ.1 (packetFiles.policyAt β Y₀).1.2.2.2 yₐ.2.1
    refine ⟨v,refillResult a₀ p β yₐ,_,S,β+1,0,t,0,
      .ring h h',.ring (q.now.pending.empty h) m,
      ⟨w.install_now g a₀' z,Watches.forward w q.watch q.now.good (Ping.chain w m)⟩,g,
      by rw [f],by rw [f];omega,by omega,?_⟩
    have v₀ := pin_reserve (β:=β) h'
    simp only [pool,earnings,holding,refillResult,changeBill,stock,reserveTime,
      spentSoFar,install] at y ⊢
    omega
  obtain ⟨v,z,b',t,p',T,j,m,o,g,cost⟩ := w.offer e (packetFiles.supplied a) q.now.toQueued
    q.now.good h₀ a₀' eq l m₀ (Nat.pos_of_ne_zero h)
  obtain ⟨r,c,rfl,f,k,h'⟩ := w.offer_notified packetFiles e g a₀' a q m
  have fix := w.offer_slots o m
  refine ⟨v,offerResult a₀ p' z pol r_b yₐ,p',T,t+extraSide pol yₐ,j,r,c,
    .next (Nat.pos_of_ne_zero h) o,f,k,g,fix.1,fix.2,cost,?_⟩
  have s : t + stock n x β z + spentSoFar n x β yₐ.1.1 u.L b ≤
      stock n x β yₐ.1 + spentSoFar n x β z.1 v.L (b+r) := by
    have q₁ := m.time
    rw [packetFiles.same_fee,packetFiles.same_fee] at q₁
    exact q₁
  dsimp only at h'
  simp only [pool,earnings,pol,offerResult,install,stock,reserveTime,spentSoFar] at s h' ⊢
  omega

/-! Run the two queues to exhaustion. The file work telescopes independently of the potential for pending obligations and late sides. -/
set_option maxHeartbeats 1000000 in
theorem travel_to_rest (packetFiles : w.Docket) (e : Output π₀ x d) (a : Reserve.Allows L Y₀)
    (a₀' : InputOK w.afterHubs a₀) (l : ∀ i ∈ L, i ∉ w.unpassed ρ B)
    {u : Delayed.Desk F w.peel.Tops (Fin n)} {yₐ : Foyer F} {b : ℕ}
    {p : Tablet F} {S : Finset ℕ}
    (q : w.Running d β L u yₐ b V r_b)
    (h₀ : w.Houses ρ N B names u S β p)
    (eq : yₐ.1.1.1 = asOffice a₀ p)
    (m₀ : p.1.1.2.1.2 + (3*n-b) < OrderTree.limit p.1.1.1) :
    ∃ v y p' T t j i k c,
      w.Travel a₀ (packetFiles.policyAt β Y₀) r_b p yₐ p' y i t j ∧
      w.Process L r_b u v k c ∧ w.Running d β L v y (b+k) V r_b ∧
      w.Houses ρ N B names v T β p' ∧ y.1.1.1 = asOffice a₀ p' ∧
      p'.1.1.1 = p.1.1.1 ∧ p'.1.1.2.1.2 ≤ p.1.1.2.1.2 + k ∧
      j + prepay p.1.1.1 T ≤ i * (2*perInsert p.1.1.1) + prepay p.1.1.1 S ∧
      t + pool n x β y + earnings n x β yₐ u.L b ≤
        pool n x β yₐ + earnings n x β y v.L (b+k) + changeBill β c := by
  cases h : busy yₐ with
  | false =>
    have z := h
    simp [busy] at z
    exact ⟨u,yₐ,p,S,0,0,0,0,0,.stop h,.stop (ReadyNow.done w q.now z.1 z.2),q,
      h₀,eq,rfl,le_rfl,by simp,by simp [changeBill]⟩
  | true =>
    obtain ⟨v,y,p',T,t,j,k,c,m⟩ := w.cycle_control packetFiles e a q h h₀ a₀' eq l (by omega)
    have y' := (w.cycle_positive m.run).2.2
    have f := m.height
    have g := m.slots
    have n₀ := m.result.now.bound
    have cap : p'.1.1.2.1.2 + (3*n-(b+k)) < OrderTree.limit p'.1.1.1 := by
      rw [f];omega
    obtain ⟨z,s,p'',T',t',j',i,r,d',path,x',q',h',eq',f',g',keep,bill⟩ :=
      travel_to_rest packetFiles e a a₀' l m.result m.place y' cap
    refine ⟨z,s,p'',T',t+t',j+j',i+1,k+r,c+d',.take m.run path,.step m.action x',?_,
      h',eq',f'.trans f,by omega,?_,?_⟩
    · rw [← Nat.add_assoc];exact q'
    · rw [f] at keep
      rw [Nat.add_mul,Nat.one_mul]
      have v₀ := m.kept
      omega
    rw [← Nat.add_assoc b k,change_add]
    have v₀ := m.bill
    omega
termination_by (3*n-b,away n x β d.1 yₐ u.L b)
decreasing_by exact w.cycle_decreases m q

/-! Transport a finite sequence of compact transitions to the data-level machine, retaining the old-file marks at every intermediate state. -/
section
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}

theorem realize_travel (packetFiles : w.Docket) (e : Log.Shows J S G σ w.ranksIn ρ)
    (step : let h := packetFiles.settingsAt β J G cert base
            w.Travel a₀ (rulesOf h) (priorityOf a₀ h) p yₐ p' y_b l t j)
    (a : w.InLine J G f₀) (y : f₀.1.1 = p) (z : frontOf a₀ f₀ = yₐ) :
    ∃ f', March a₀ (packetFiles.settingsAt β J G cert base) f₀ f' l t j ∧
      w.InLine J G f' ∧ f'.1.1 = p' ∧ frontOf a₀ f' = y_b := by
  dsimp only at step
  induction step generalizing f₀ with
  | stop h =>
    rw [← z] at h
    exact ⟨_,.stop h,a,y,z⟩
  | take u _ ih =>
    rw [← y,← z] at u
    obtain ⟨g,r,b,c,d⟩ := w.realize_cycle packetFiles e a u
    obtain ⟨g',r',b',c',d'⟩ := ih b c d
    exact ⟨_,.take r r',b',c',d'⟩

/-! Outcome of exhausting the queues at one explicit cut. Both the old mark board and the mixed rank table remain live for the next cut. -/
section
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}

structure Resting (a : Front.Data F) (h : Splice.Settings F)
    (ρ : Fin n → ℕ) (N B : ℕ) (names : Mem ℕ)
    (d : Alarm.Record) (β : ℕ) (L : Set (Fin n)) (V : w.afterHubs.Resolution)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (f f' : LineUp F) (S T : Finset ℕ)
    (b t j k c : ℕ) : Prop where
  run : ∃ i, March a h f f' i t j ∧ i ≤ limitAt a h f d.1
  history : w.Process L (priorityOf a h) u v k c
  state : w.Running d β L v (frontOf a f') (b+k) V (priorityOf a h)
  idle : f'.2.1.1.1 = 0 ∧ f'.2.2.1.1.1 = 0
  mixed : w.Houses ρ N B names v T β f'.1.1
  marks : w.InLine h.1.1.1 h.1.1.2 f'
  height : lineHeight f' = lineHeight f
  slots : f'.1.1.1.1.2.1.2 ≤ f.1.1.1.1.2.1.2 + k
  kept : j + prepay (lineHeight f) T ≤ t * (2*perInsert (lineHeight f)) + prepay (lineHeight f) S
  bill : t + pool n x β (frontOf a f') + earnings n x β (frontOf a f) u.L b ≤
    pool n x β (frontOf a f) + earnings n x β (frontOf a f') v.L (b+k) + changeBill β c

/-! Every axis issued in a skipped interval is old. The chargeable trial set is unchanged, even though many mathematical moves may have occurred. -/
section
variable {ag : Agenda} {grp : PriorityTree.Board}

theorem span_trials (inj : Function.Injective ρ)
    (pass : w.Passed ρ old pins N u names B v₀ p₀) :
    w.trials v₀.L = w.trials u.L := by
  ext i
  have y := (w.span_values inj pass i).1
  simp only [trials,mem_filter,y]
  have z (e : i ∈ w.Stretch ρ N B) := (mem_filter.mp e).2.1
  tauto

theorem span_ordered (inj : Function.Injective ρ)
    (pass : w.Passed ρ old pins N u names B v₀ p₀) (β : ℕ) :
    orderedCost (setup x n β) v₀.L = orderedCost (setup x n β) u.L := by
  rw [w.ordered_trials,w.ordered_trials,w.span_trials inj pass]

theorem span_stamp (pass : w.Passed ρ old pins N u names B v₀ p₀)
    (q : w.Account d β L u zₐ b V) (i : w.peel.Tops)
    (k : zₐ.2.2 (Reserve.addr w.afterHubs i) = true) : (v₀.M i).wide := by
  have c := q.pending.stamped i k
  have v := w.span_live pass (w.afterHubs.hub i)
  rw [w.afterHubs.own] at v
  rw [v (q.good.frame.touched i c)]
  exact c

/-! Recover a full queue account at the new boundary using the exact trial count. The current agenda flags remain sound because old live cells did not change. -/
theorem span_account (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (inj : Function.Injective ρ) (a : InputOK w.afterHubs a₀)
    (q : w.Account d β (w.eligible ρ Z₀ N) u zₐ b V)
    (pass : w.Passed ρ old pins N u names B v₀ p₀)
    (end₀ : w.Stops ρ Z₀ B v₀ b₁) (f : w.Frozen d zₐ.1.2 v₀)
    (h : w.Houses ρ B B p₀ v₀ S β p) :
    w.Account d β (w.eligible ρ Z₀ B) v₀ (install a₀ p zₐ) b₁ V := by
  obtain ⟨c,l⟩ := w.state_at g m V end₀
  refine ⟨⟨⟨end₀.chain,w.as_office c.frame h a,f.enough,?_⟩,?_⟩,c,l⟩
  · rw [w.span_ordered inj pass]
    exact q.lists
  exact ⟨w.span_stamp (zₐ:=zₐ) pass q,fun _ y e => False.elim (y.2 (end₀.done.1 _ y.1 e))⟩

end

end

end

end NR53.Front.Look
