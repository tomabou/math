import NR53.SilentMaskLookup
import NR53.LadderLaneShifts
import NR53.GateRankCut
import NR53.SilentPriorStart

/-! Check permission at an arbitrary old boundary. For an inactive axis only the earliest active member of its parent matters. -/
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

theorem past_key (cut : Log.Cut J G w.ranksIn ρ N α) (i : Fin n) (v : w.guide.active i) :
    pastAt G α i.val = true ↔ ρ i < N :=
  decide_eq_true_iff.trans (cut.2 i (mem_filter.mpr ⟨mem_univ _,v⟩))

theorem passive_badge (cut : Log.Cut J G w.ranksIn ρ N α) (h : w.HeadsAt ρ tips)
    (i : Fin n) :
    (let j := tips (w.guide.stage.pin i).val
     decide (0 < j) && pastAt G α (j-1)) = true ↔
       ∃ l, w.guide.active l ∧ ρ l < N ∧ w.parts.ofAxis l = w.parts.ofAxis i := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,v⟩
    obtain ⟨l,a,y,t⟩ := h.valid _ e.ne'
    rw [t,Nat.add_sub_cancel] at v
    exact ⟨l,a,(w.past_key cut l a).mp v,Subtype.ext y⟩
  rintro ⟨l,a,r,d⟩
  obtain ⟨j,q,_,e,t⟩ := h.head l a
  have u : w.guide.stage.pin l = w.guide.stage.pin i := congrArg Subtype.val d
  rw [← u,t,Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _,(w.past_key cut j q).mpr (e.trans_lt r)⟩

theorem badge_allows (cut : Log.Cut J G w.ranksIn ρ N α) (h : w.HeadsAt ρ tips) (β : ℕ) :
    Reserve.Allows (w.eligible ρ Z₀ N) (applies (setup x n β) (badge tips G α)) := by
  intro i
  simp only [applies,badge,Bool.false_or,w.setup_old,w.lane_head]
  change _ ↔ (∃ l, w.guide.active l ∧ ρ l < N ∧ w.parts.ofAxis l = w.parts.ofAxis i) ∧
    (w.guide.active i → ρ i < N)
  by_cases v : w.guide.active i
  · rw [ite_eq_left v,w.past_key cut i v]
    exact ⟨fun e => ⟨⟨i,v,e,rfl⟩,fun _ => e⟩,fun d => d.2 v⟩
  rw [ite_eq_right v,w.passive_badge cut h i]
  exact ⟨fun e => ⟨e,fun r => (v r).elim⟩,And.left⟩

/-! The next boundary is the immediate cut after the original key, including if the work at this rank produces more than one entry. -/
section
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}

def badgePast (tips : Mem ℕ) (G : Log.Book) (i : ℕ) :=
  badge tips G (OrderTree.loc G.1.1 (G.2.1 i)+1)

theorem past_allows (a : w.guide.active i₁)
    (o : Log.Shows J S' G σ w.ranksIn ρ) (h : w.HeadsAt ρ tips) (β : ℕ) :
    Reserve.Allows (w.eligible ρ Z₀ (ρ i₁+1))
      (applies (setup x n β) (badgePast tips G i₁.val)) :=
  w.badge_allows (o.cut_past (x:=i₁) (mem_filter.mpr ⟨mem_univ _,a⟩)) h β

theorem seed_space (a : Front.Data F) (c : Reserve.Config F)
    (m : Log.Marks) (s : Sides) (i k : ℕ)
    (h : p.1.1.2.1.2 + (3*n-b) < OrderTree.limit p.1.1.1) :
    let f := solitary a c p i m s
    f.1.1.1.1.2.1.2 + (3*n-(b+k)) < OrderTree.limit (lineHeight f) := by
  change (seedDesk a c p i).1.1.2.1.2 + _ < OrderTree.limit (seedDesk a c p i).1.1.1
  rw [(seed_grant a c p i).1,(seed_grant a c p i).2.1]
  omega

/-! Look for the old direction in this output block only. The ghost rank bin disappears by uniqueness of the active rank. -/
section
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}

def movedName (s : Reserve.Shifts F) (o : Reserve.Log F) (l i : ℕ) :=
  firstAfter (reaches s o i) l (o.2.2-l)

theorem name_at_cut (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (V : w.afterHubs.Resolution) (f : Function.Injective ρ)
    (a : w.guide.active i₁) (idx : w.Ranks ρ rₐ)
    (h : w.Names ρ (ρ i₁) u names) (s : w.ShiftsCorrect Sₐ)
    (q : w.Stops ρ Z₀ (ρ i₁) u b)
    (c : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀ k)
    (d : v₀.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)))
    (y : Reserve.Written w.afterHubs oₐ v₀.L v₀.order v₀.next) :
    w.Names ρ (ρ i₁+1) v₀ (store names (i₁.val+2) (movedName Sₐ oₐ u.next i₁.val)) := by
  have e := w.renamed (β:=0) g m V q f idx h s c d y
  simp only [Reserve.rename,w.exact_key idx f a,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel] at e
  exact e

theorem new_label (h : w.Houses ρ (ρ i₁) (ρ i₁+1) names v₀ S β p)
    (f : Function.Injective ρ) (a : w.guide.active i₁)
    (y : w.Names ρ (ρ i₁+1) v₀ (store names (i₁.val+2) t)) :
    w.Houses ρ (ρ i₁+1) (ρ i₁+1) (store names (i₁.val+2) t) v₀ S β (setName p i₁.val t) := by
  obtain ⟨j,l,v⟩ := y.first _ a (lt_add_one _)
  rw [store_same] at v
  have q := w.splice_order h.mixed _ l.1
  exact w.house_named h f (by omega)

/-! An empty queue is a valid restart representation of a closed logical state. No marks from the previous agenda have to be materialized. -/
def parked (a : Front.Data F) (p : Tablet F) (Q : Reserve.Index) :=
  fromTable a p Q (Reserve.nil,fun _ => false)

theorem reset_queue (h : w.Houses ρ N N names u S β p)
    (q : w.Account d β L u zₐ b V)
    (a : InputOK w.afterHubs a₀) (e : u.Done w.afterHubs L) :
    w.Account d β L u (parked a₀ p zₐ.1.2) b V :=
  ⟨⟨⟨q.reached,w.as_office q.good.frame h a,q.ready,q.lists⟩,
    ⟨fun _ y => (Bool.false_ne_true y).elim,fun _ y t => False.elim (y.2 (e.1 _ y.1 t))⟩⟩,q.good,q.bound⟩

abbrev Pause (F : Type) := (Tablet F × Log.Marks) × Sides

def afterName (f : LineUp F) (i t : ℕ) : Pause F :=
  ((setName f.1.1 i t,f.1.2),f.2.2.2)

structure AtRest (d : Alarm.Record) (β : ℕ) (ρ : Fin n → ℕ)
    (Z : Fin n → Finset w.peel.Free) (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n))
    (b : ℕ) (V : w.afterHubs.Resolution) (S : Finset ℕ) (names : Mem ℕ)
    (a : Front.Data F) (J : ℕ) (G : Log.Book) (f : Pause F) : Prop where
  stop : w.Stops ρ Z N u b
  house : w.Houses ρ N N names u S β f.1.1
  labels : w.Names ρ N u names
  state : w.Account d β (w.eligible ρ Z N) u (parked a f.1.1 f.1.2.1) b V
  watch : w.Watches (w.eligible ρ Z N) u f.2
  marks : w.TracksMarks J G f.1.2.1 f.1.2

/-! After the local run, transfer the name to an explicit exception and reestablish the same stopped invariant at the next cut. -/
set_option maxHeartbeats 1000000 in
theorem rest_named {k₁' : ℕ} (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁)
    (idx : w.Ranks ρ rₐ) (s : w.ShiftsCorrect Sₐ) (a' : InputOK w.afterHubs a₀)
    (h : w.Names ρ (ρ i₁) u names) (q : w.Stops ρ Z₀ (ρ i₁) u b)
    (c : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) w.fixedOld u v₀ k₁')
    (end₀ : w.Resting a₀ h₁ ρ (ρ i₁) (ρ i₁+1) names d β (w.eligible ρ Z₀ (ρ i₁+1)) V
      v₀ v₃ f₀ f₁ S T₁ (b+k₁') t j k j₂) :
    let t₀ := movedName Sₐ (history a₀ f₁.1.1.1) u.next i₁.val
    w.AtRest d β ρ Z₀ (ρ i₁+1) v₃ (b+k₁'+k) V T₁ (store names (i₁.val+2) t₀)
      a₀ h₁.1.1.1 h₁.1.1.2 (afterName f₁ i₁.val t₀) := by
  have l := c.trans (Process.chain w end₀.history)
  have z := Process.done w end₀.history
  have nm := w.name_at_cut g m V f a idx h s q l z end₀.state.now.state.writes
  have p := w.new_label end₀.mixed f a nm
  have st := q.next l z
  rw [← Nat.add_assoc] at st
  exact ⟨st,p,nm,w.reset_queue p end₀.state.now.toAccount a' z,end₀.state.watch,end₀.marks⟩

/-! Both the silent intervals and the explicit boundaries are expressed with the same rest invariant. -/
section
variable {f₂ f₃ : Pause F}

def passTo (f : Pause F) (l : ℕ) : Pause F :=
  ((advanceTo f.1.1 l,f.1.2),f.2)

theorem span_at_rest (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (a : InputOK w.afterHubs a₀)
    (q : w.AtRest d β ρ Z₀ N u b V S names a₀ J G f₂)
    (pass : w.Passed ρ old pins N u names B v₀ p₀) (end₀ : w.Stops ρ Z₀ B v₀ b₁)
    (z : w.Frozen d f₂.1.2.1 v₀) (nm : w.Names ρ B v₀ p₀)
    (l : w.Watches (w.eligible ρ Z₀ B) v₀ f₂.2)
    (h : w.Houses ρ B B p₀ v₀ S β (advanceTo f₂.1.1 v₀.next)) :
    w.AtRest d β ρ Z₀ B v₀ b₁ V S p₀ a₀ J G (passTo f₂ v₀.next) :=
  ⟨end₀,h,nm,w.span_account g m f a q.state pass end₀ z h,l,q.marks⟩

theorem rest_space (q : w.Resting a₀ h₁ ρ N B names d β L V u v₃ f₀ f₁ S T₁ b t j k j₂)
    (h : f₀.1.1.1.1.2.1.2 + (3*n-b) < OrderTree.limit (lineHeight f₀)) :
    f₁.1.1.1.1.2.1.2 + (3*n-(b+k)) < OrderTree.limit (lineHeight f₁) := by
  rw [q.height]
  have e := q.slots
  have z := q.state.now.bound
  omega

end

end

end

end NR53.Front.Look
