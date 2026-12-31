import NR53.BundlePriorStamps
import NR53.BundleWatchSleeping
import NR53.BundleRestBill
import NR53.BundleChecksTotal

/-! The prior steps consumed before an implicit pass leave the same or more free space in the ranked tree. -/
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

theorem skip_ranks (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (e : Output π₀ x d) (h : w.Frozen d Q u)
    (r : w.Memorized ρ base old) (p : w.Indexed old pins) (h₀ : w.Names ρ N u names)
    (s : w.Stops ρ Z₀ N u b) (l : N ≤ B) (c : w.Clear ρ Z₀ Q u N B) :
    ∃ v y k, b ≤ k ∧ w.Passed ρ old pins N u names B v y ∧ w.Stops ρ Z₀ B v k ∧
      w.Frozen d Q v ∧ w.Names ρ B v y := by
  induction B, l using Nat.le_induction with
  | base => exact ⟨u,names,b,le_rfl,.init,s,h,h₀⟩
  | succ B hB ih =>
    obtain ⟨v,y,k,q₀',t,z,q,w₀⟩ := ih (fun i b => c i (w.stretch_sub (Nat.le_succ _) b))
    by_cases a : w.Hole ρ B
    · have j := w.empty_cut a z w₀
      exact ⟨v,y,k,q₀',t.gap a,j.1,q,j.2⟩
    unfold Hole at a
    push Not at a
    obtain ⟨i,a,rfl⟩ := a
    obtain ⟨j,d₁,d₂⟩ := c i (mem_filter.mpr ⟨mem_univ _,a,hB,lt_add_one _⟩)
    have l₀ := Nat.eq_zero_of_le_zero ((w.span_late (Z₀:=Z₀) f t i).trans_eq d₂)
    obtain ⟨v',k',s₀,u₀,m₀,b₀,q₀,y₀⟩ := w.named_cut g m f a j e q r p w₀ z d₁ l₀
    exact ⟨_,_,_,q₀'.trans (Nat.le_add_right _ (k'+1)),t.one a j s₀ u₀ m₀,b₀,q₀,y₀⟩

theorem pass_room (l : b ≤ k) (z : spaceLeft n b f₂) (r : ℕ) :
    spaceLeft n k (passTo f₂ r) := by
  change f₂.1.1.1.1.2.1.2 + (3*n-k) < OrderTree.limit (pauseHeight f₂)
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_left l (3*n)) _) z

/-! A deterministic implicit pass with the amortized cost of pointer reads and the full cut invariants. -/
set_option maxHeartbeats 1600000 in
theorem roster_interval (F : Type) [Field F] [DecidableEq F] :
    ∃ (prog : Code F (Switch F) ((Pointers × ℕ) × Tablet F)) (C : ℕ), 0 < C ∧ ∀ {n : ℕ} {U H : Type}
      [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F}
      {P : H → FamilyOut F (Fin n)} (w : Look R x P)
      {J N α β b : ℕ} {S T : Finset ℕ} {G : Log.Book} {M : PriorityTree.Board}
      {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {π₀ : Alarm.Plan} {d : Alarm.Record}
      {u : Delayed.Desk F w.peel.Tops (Fin n)} {a₀ : Front.Data F}
      {s : Pause F} {a : Pointers} {base names : Mem ℕ} {h : Bundle.Directory}
      {V : w.afterHubs.Resolution},
    Ranked w.guide ρ → w.Timetable ρ Z → Function.Injective ρ → Output π₀ x d →
    w.Memorized ρ base (oldRead s.1.1.2.1.1.1) → w.Indexed (oldRead s.1.1.2.1.1.1) s.1.1.2.1.1.2 →
    N ≤ n → (∀ i, w.guide.active i → ρ i < n) →
    Log.Shows J S G w.dye w.ranksIn ρ → Log.blocksAt J G (w.attention s.1.2.1) M →
    Log.Cut J G w.ranksIn ρ N α →
    w.Roster h → Organized h s.2 → Bundle.Indexed s.2 → w.Stamps u s.2 a →
    InputOK w.afterHubs a₀ → w.AtRest d β ρ Z N u b V T names a₀ J G (shown h s) → spaceLeft n b s →
    let z := prog.run (switchInput J G M α a₀ β s.1.1 s.2 a)
    z.2 + C * (Head.credit s.2 z.1.1.1 * toll β s.1.1) ≤
      C * ((Head.credit s.2 a + 2) * toll β s.1.1 + (J+2)) ∧
    ∃ B, Log.StopsAt J G w.ranksIn (w.borders (w.eligible ρ Z N) u s.1.2.1) ρ N n B z.1.1.2 ∧
    ∃ (v : Delayed.Desk F w.peel.Tops (Fin n)), ∃ y k, let dst := passTo s v.next;
      b ≤ k ∧
      w.Passed ρ (oldRead s.1.1.2.1.1.1) s.1.1.2.1.1.2 N u names B v y ∧
      w.AtRest d β ρ Z B v k V T y a₀ J G (shown h dst) ∧ spaceLeft n k dst ∧
      w.Amortized β ρ N u s B v dst 0 0 0 ∧ w.Stamps v dst.2 z.1.1.1 ∧ dst.1.1 = z.1.2 := by
  obtain ⟨prog,C,out⟩ := travel_program F
  refine ⟨prog,C+1,Nat.succ_pos _,?_⟩
  intro n U H _ D R x P w J N α β b S T G M ρ Z π₀ d u a₀ s a base names h V
    g tm f ev r idx l k file blocks cut roster organized fresh stamps valid q cap
  let inp := switchInput J G M α a₀ β s.1.1 s.2 a
  dsimp only
  rw [show (prog.run (switchInput J G M α a₀ β s.1.1 s.2 a)).1 = Reserve.Splice.travel inp from (out inp).1]
  refine ⟨w.gate_charge stamps (J:=J) (G:=G) (M₀:=M) (α:=α)
    (a₀:=a₀) (k:=β) (p:=s.1.1) ((out inp).2.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))),?_⟩
  have fr := q.state.good.frame
  obtain ⟨b₁,b₂⟩ := w.notice_heads roster organized fresh q.watch stamps
    (w.as_office fr q.house valid) J G M α
  obtain ⟨B,h₀⟩ := w.next_gate (Z₀:=Z) (u:=u) file blocks cut l k
  rw [← b₁] at h₀
  have c := w.border_clear h₀
  obtain ⟨v,y,k₀,more,b₀,z₁,q₀,t₀⟩ :=
    w.skip_ranks g tm f ev (w.frozen_at q.state.toBuffer) r idx q.labels q.stop h₀.1 c
  have ends := w.watches_forward f b₀ q.watch
  have sh := w.house_cross f g r idx q.house b₀ (w.cut_dead g tm q.stop) c fr.toSheet
  have st := w.span_at_rest g tm f valid q b₀ z₁ q₀ t₀ ends sh
  have d₀ : (Reserve.Splice.travel inp).2 = advanceTo s.1.1 v.next :=
    w.gate_result (a₀:=a₀) (k:=β) (M₀:=M) (s₂:=s.2) (a₂:=a) f file cut h₀.2.2.1 b₀ q.house.frontier
  exact ⟨B,h₀,v,y,k₀,more,b₀,st,pass_room more cap _,
    w.amortize_pass (f₂:=s) f b₀ q.state.good c β,w.stamps_span b₀ b₂,d₀.symm⟩

/-! A witness for the complete logical sequence behind the sparse scan, including all silent primary postings. -/
section
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {top₀ : Mem ℕ} {lit₀ : Reserve.Index}
variable {a₃ t₄ k₄ : ℕ} {r₄ : Mem ℕ} {v₅ : Delayed.Desk F w.peel.Tops (Fin n)}

inductive Playback (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) (r old pins : Mem ℕ) :
    Delayed.Desk F w.peel.Tops (Fin n) → Delayed.Desk F w.peel.Tops (Fin n) → ℕ → Prop where
  | idle {u : Delayed.Desk F w.peel.Tops (Fin n)} : Playback ρ Z r old pins u u 0
  | join {u v z : Delayed.Desk F w.peel.Tops (Fin n)} {c e : ℕ} : Playback ρ Z r old pins u v c → Playback ρ Z r old pins v z e →
      Playback ρ Z r old pins u z (c+e)
  | normal {i : Fin n} {u v z : Delayed.Desk F w.peel.Tops (Fin n)} {k t c b : ℕ} {names : Mem ℕ} :
      ρ i < n → w.Stops ρ Z (ρ i) u b →
      w.guide.active i → ¬w.opening (w.parts.ofAxis i) →
      w.OrdinaryStart i u v k → w.UsesMemo old pins names i u v →
      Delayed.Chain w.afterHubs (w.eligible ρ Z (ρ i+1)) w.fixedOld u v k →
      w.Process (w.eligible ρ Z (ρ i+1)) r v z t c → Playback ρ Z r old pins u z c
  | visit {u v : Delayed.Desk F w.peel.Tops (Fin n)} {t c b N : ℕ} : N ≤ n → w.Stops ρ Z N u b →
      w.Process (w.nextSet ρ Z N) r u v t c → Playback ρ Z r old pins u v c

theorem Playback.checked (h : w.Playback ρ Z₀ r_b old pins u v₀ j₂) :
    w.Checked ρ Z₀ u v₀ j₂ := by
  induction h with
  | idle => exact Checked.free w .nil
  | join _ _ a b => exact Checked.trans w a b
  | normal l s _ _ _ _ e p => exact w.check_rank l s e p
  | visit l s p => exact w.check_process l s .nil p

theorem replay_ordinary (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    (d : u.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁)))
    (o : w.OrdinaryStart i₁ u v₀ k) :
    let L := w.eligible ρ Z₀ (ρ i₁+1)
    Delayed.Chain w.afterHubs L w.fixedOld u v₀ k ∧
    Waiting w.afterHubs L v₀ i₁ ∧ Dormant w.afterHubs L v₀ := by
  rcases o with ⟨rfl,rfl,p⟩|⟨rfl,h,j,t,z,p,q,l,rfl⟩
  · exact ⟨.nil,w.live_ready f c s d p⟩
  have y : j ∈ w.eligible ρ Z₀ (ρ i₁ + 1) := by
    refine ⟨⟨i₁,a,lt_add_one _,p.symm⟩,fun k => ?_⟩
    have u := (w.guide.falls _).mpr k
    omega
  have b : ¬w.guide.active j := fun e => by have := (w.guide.falls _).mpr e;omega
  have h' : ¬(u.M (w.afterHubs.ofAxis j)).live := by rw [w.same_child c p];exact h
  exact ⟨.step .nil (.wake y (fun k => b k.2) h' l),
    (w.wake_ready f a c s d (w.before_dead s.frame (w.cut_window m s d) c h) p b l).2⟩

/-! Replay the primary posting skipped by a silent step. Its logical list of late tests is empty. -/
theorem playback_silent (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (e : Output π₀ x d) (h : w.Frozen d Q u)
    (s : w.Stops ρ Z₀ (ρ i₁) u b) (y : w.OrdinaryStart i₁ u v₀ k)
    (r₁ : w.UsesMemo old pins names i₁ u v₀) (p : w.afterHubs.permits v₀.M i₁)
    (z : Reserve.degree Q (i₁.val+1) = 0)
    (l : w.stillLate (w.eligible ρ Z₀ (ρ i₁)) u i₁ = 0)
    (lt : ρ i₁ < n) (r : Mem ℕ) :
    w.Playback ρ Z₀ r old pins u (plain v₀ i₁) 0 ∧
      w.Stops ρ Z₀ (ρ i₁+1) (plain v₀ i₁) (b+(k+1)) := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  have d' := (w.state_at g m V s).1
  obtain ⟨t,j,o⟩ := w.replay_ordinary m f a c d' s.done y
  have q := t.good (w.lift_cut g m d' s.done)
  obtain ⟨r₀,r',_⟩ := w.prefix_same y
  have n₀ : ¬v₀.L.used i₁ := by rw [r₀];exact w.cut_unused a d'
  have u₀ : ¬Heard w.afterData v₀.L v₀.order i₁ := by rw [r₀,r'];exact w.frozen_silent e h s a z
  have x₀ : Competent V v₀ := ⟨q.frame,q.fresh⟩
  let L := w.eligible ρ Z₀ (ρ i₁+1)
  have v : Delayed.Move w.afterHubs L w.fixedOld v₀ (plain v₀ i₁) :=
    quiet_move x₀ (w.in_more a) p n₀ u₀
  have l' := w.no_late f c p y l
  have t₀ := finish_plain n₀ j o (w.frozen_clear e h a z l')
  have j₀ : w.Interaction L r v₀ (plain v₀ i₁) 1 (w.stillLate L (plain v₀ i₁) i₁) :=
    .issue (.step .nil v) n₀ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  have f₀ : w.stillLate L (plain v₀ i₁) i₁ = 0 := l'
  rw [f₀] at j₀
  exact ⟨.normal lt s a c y r₁ t (.step j₀ (.stop t₀)),s.next (t.step v) t₀⟩

/-! Every implicit interval has a playback with zero tests; no saved or frozen entries are assumed for intermediate ranks. -/
theorem playback_span (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (e : Output π₀ x d) (h : w.Frozen d Q u)
    (s : w.Stops ρ Z₀ N u b) (y : w.Names ρ N u names)
    (lt : ∀ i, w.guide.active i → ρ i < n)
    (p : w.Passed ρ old pins N u names B v₀ p₀) (c : w.Clear ρ Z₀ Q u N B)
    (r : Mem ℕ) :
    w.Playback ρ Z₀ r old pins u v₀ 0 ∧ w.Frozen d Q v₀ ∧
    ∃ k, w.Stops ρ Z₀ B v₀ k ∧ w.Names ρ B v₀ p₀ := by
  induction p with
  | init => exact ⟨.idle,h,b,s,y⟩
  | gap t a ih =>
    obtain ⟨q,z,k,l,t₀⟩ := ih (fun i h => c i (w.stretch_sub (Nat.le_succ _) h))
    exact ⟨q,z,k,w.empty_cut a l t₀⟩
  | @one i v z names' k t a o l used pr ih =>
    obtain ⟨q,u₀,b',s',v'⟩ := ih (fun i h => c i (w.stretch_sub (Nat.le_succ _) h))
    obtain ⟨_,d₁,d₂⟩ := c i (mem_filter.mpr ⟨mem_univ _,a,w.span_le t,lt_add_one _⟩)
    have l₀ := Nat.eq_zero_of_le_zero ((w.span_late (Z₀:=Z₀) f t i).trans_eq d₂)
    obtain ⟨p₀,s₁⟩ := w.playback_silent g m f a o e u₀ s' l used pr d₁ l₀ (lt i a) r
    obtain ⟨V,_⟩ := visible_resolution w.afterHubs
    have d' := (w.state_at g m V s').1
    obtain ⟨_,r₀⟩ := (p₀.checked w).run
    exact ⟨.join q p₀,w.frozen_more u₀ l a,_,s₁,
      w.plain_names f a o l d' (w.cut_window m d' s'.done) v' r₀⟩

end

end NR53.Front.Look
