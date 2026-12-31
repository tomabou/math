import NR53.QuietSpanHistory
import NR53.GateRankCut

/-! A silent step never changes a live cell or a cell outside the activated input part. -/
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
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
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

theorem cell_kept (c : ¬w.opening (w.parts.ofAxis i₁))
    (t : w.OrdinaryStart i₁ u v₀ k) (j : Fin n)
    (r : (u.M (w.afterHubs.ofAxis j)).live ∨ w.afterHubs.ofAxis j ≠ w.afterHubs.ofAxis i₁) :
    v₀.M (w.afterHubs.ofAxis j) = u.M (w.afterHubs.ofAxis j) := by
  rcases t with ⟨_,rfl,_⟩|⟨_,l,f,_,_,h,_,_,rfl⟩
  · rfl
  apply wake_away
  intro v
  have y := v.trans (w.same_child c h)
  exact l (by rw [← y];exact r.resolve_right (not_not.mpr y))

theorem span_live (h : w.Passed ρ old pins N u names B v₀ p₀) (j : Fin n)
    (l : (u.M (w.afterHubs.ofAxis j)).live) :
    v₀.M (w.afterHubs.ofAxis j) = u.M (w.afterHubs.ofAxis j) := by
  induction h with
  | init => rfl
  | gap _ _ ih => exact ih
  | one _ _ c t _ _ ih =>
    exact (w.cell_kept c t j (.inl (by rwa [ih]))).trans ih

/-! An old surviving group not yet live at the end has no primary preceding the new cut. -/
def BeforeDead (ρ : Fin n → ℕ) (N : ℕ)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) :=
  ∀ j, ¬w.opening (w.parts.ofAxis j) →
    ¬(u.M (w.afterHubs.ofAxis j)).live → w.BeforePart ρ N j

theorem cut_dead (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (t : w.Stops ρ Z₀ N u b) : w.BeforeDead ρ N u := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  have z := (w.state_at g m V t).1
  exact fun _ c => w.before_dead z.frame (w.cut_window m z t.done) c

theorem span_dead (inj : Function.Injective ρ) (h : w.Passed ρ old pins N u names B v₀ p₀)
    (s : w.BeforeDead ρ N u) : w.BeforeDead ρ B v₀ := by
  induction h with
  | init => exact s
  | @gap B v p y g ih =>
    rintro j c t ⟨i,a,r,e⟩
    exact ih j c t ⟨i,a,lt_of_le_of_ne (Nat.le_of_lt_succ r) (g _ a),e⟩
  | @one i v t p k y a c r z d ih =>
    rintro j c₀ u₀ ⟨l,b,h,e⟩
    have o : w.afterHubs.ofAxis j ≠ w.afterHubs.ofAxis i :=
      fun f => u₀ (by rw [f];exact d.1)
    have g : ¬(v.M (w.afterHubs.ofAxis j)).live :=
      fun m => u₀ (show (t.M (w.afterHubs.ofAxis j)).live from by rw [w.cell_kept c r j (.inr o)];exact m)
    have ll : ρ l = ρ i := le_antisymm (Nat.le_of_lt_succ h)
      (le_of_not_gt fun x => ih _ c₀ g ⟨l,b,x,e⟩)
    have f : l = i := by
      exact inj ll
    subst l
    exact o (w.same_child c e.symm)

/-! The old parent name of a group first accessed within a span is strictly earlier than the access. A later unmarked rank cannot redirect it. -/
def PriorName (ρ : Fin n → ℕ) (B l : ℕ) :=
  l = 1 ∨ ∃ j, w.guide.active j ∧ ρ j < B ∧ l = j.val + 2

def Material (ρ : Fin n → ℕ) (B : ℕ) (old pins names : Mem ℕ)
    (j : Fin n) (C : Hubs.Cell F (Fin n)) :=
  pins (w.guide.stage.pin j).val = C.pin.val ∧
  C.time = names (old C.pin.val) ∧ w.PriorName ρ B (old C.pin.val) ∧
  (C.wide ↔ C.pin = w.afterHubs.hub (w.afterHubs.ofAxis j)) ∧ C.live

theorem parent_prior (a : w.ParentCode ρ B j₁ l) : w.PriorName ρ B l := by
  rcases a with ⟨e,_⟩|⟨_,i,h,y,t,_⟩
  · exact .inl e
  exact .inr ⟨i,h,y,t⟩

theorem prior_store (h : w.PriorName ρ (ρ i₁) l) :
    store names (i₁.val+2) k l = names l := by
  apply store_other
  rcases h with rfl|⟨j,_,z,rfl⟩
  · omega
  intro e
  exact z.ne (congrArg ρ (Fin.ext (by omega)))

theorem material_more {C : Hubs.Cell F (Fin n)}
    (h : w.Material ρ B old pins names j₁ C)
    (l : ∀ i, w.PriorName ρ B i → p₀ i = names i) :
    w.Material ρ (B+1) old pins p₀ j₁ C := by
  refine ⟨h.1,h.2.1.trans (l _ h.2.2.1).symm,?_,h.2.2.2⟩
  exact h.2.2.1.imp_right (by rintro ⟨j,a,t,b⟩;exact ⟨j,a,t.trans (lt_add_one _),b⟩)

/-! A first activation is determined by two saved records. Only the contacted column and its referenced position need to be materialized. -/
theorem cell_start (g : Ranked w.guide ρ) (m : w.Memorized ρ base old) (p : w.Indexed old pins)
    (s : w.BeforeDead ρ (ρ i₁) u)
    (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (t : w.UsesMemo old pins names i₁ u v₀) (y : w.afterHubs.permits v₀.M i₁)
    (b : ¬(u.M (w.afterHubs.ofAxis i₁)).live)
    (e : w.afterHubs.ofAxis j₁ = w.afterHubs.ofAxis i₁) :
    w.Material ρ (ρ i₁) old pins names j₁ (v₀.M (w.afterHubs.ofAxis j₁)) := by
  obtain ⟨j,x,h,l,rfl⟩ := t b
  have u' := w.same_child c h
  obtain ⟨i,_,z,_,q⟩ := w.saved_pick g m a (s i₁ c b) p
  have f : i = j := Fin.ext (z.symm.trans l)
  subst i
  have v : w.guide.stage.pin j₁ = w.guide.stage.pin i₁ := congrArg Subtype.val (w.parent_of_child e)
  have r : w.afterHubs.ofAxis j₁ = w.afterHubs.ofAxis j := e.trans u'.symm
  have k := y.1
  rw [← e] at k
  refine ⟨?_,?_,?_,?_,k⟩ <;>
    simp only [Delayed.Desk.wakeAt,r,wake_here,v,l,iff_self,w.parent_prior q]

/-! With an injective old ranking each nonempty rank adds exactly one axis. Count only the active positions. -/
theorem span_empty (ρ : Fin n → ℕ) (N : ℕ) :
    w.Stretch ρ N N = ∅ := by
  ext i
  simp [Stretch]

theorem span_hole (h : w.Hole ρ B) :
    w.Stretch ρ N (B+1) = w.Stretch ρ N B := by
  ext i
  simp only [Stretch,mem_filter,mem_univ,true_and]
  by_cases y : w.guide.active i
  · simp only [y,true_and]
    have := h _ y
    omega
  simp only [y,false_and]

theorem span_one (f : Function.Injective ρ) (a : w.guide.active i₁) (z : N ≤ ρ i₁) :
    w.Stretch ρ N (ρ i₁+1) = insert i₁ (w.Stretch ρ N (ρ i₁)) := by
  ext j
  simp only [Stretch,mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨h,b,c⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ c) with e|e
    · exact .inr ⟨h,b,e⟩
    exact .inl (f e)
  rintro (rfl|⟨h,b,c⟩)
  · exact ⟨a,z,lt_add_one _⟩
  exact ⟨h,b,c.trans (lt_add_one _)⟩

theorem span_size (f : Function.Injective ρ)
    (h : w.Passed ρ old pins N u names B v₀ p₀) :
    v₀.next = u.next + #(w.Stretch ρ N B) := by
  induction h with
  | init => rw [w.span_empty,card_empty,add_zero]
  | gap _ e ih => rw [w.span_hole e,ih]
  | one p a _ t _ _ ih =>
    rw [w.span_one f a (w.span_le p),card_insert_of_notMem (by simp [Stretch])]
    simp only [plain,(w.prefix_same t).2.2,ih,add_assoc]

/-! Recover every primary, its direction, its final timestamp and old rank name after an entire span by an interval test and a count. -/
theorem span_values (f : Function.Injective ρ)
    (h : w.Passed ρ old pins N u names B v₀ p₀) (j : Fin n) :
    let live := j ∈ w.Stretch ρ N B
    let pos := u.next + #(w.Stretch ρ N (ρ j))
    (v₀.L.used j ↔ live ∨ u.L.used j) ∧
    v₀.L.v j = (if live then Skew.axis F j else u.L.v j) ∧
    v₀.order j = (if live then pos else u.order j) ∧
    p₀ (j.val+2) = (if live then pos else names (j.val+2)) := by
  dsimp only
  induction h with
  | init => simp only [w.span_empty,notMem_empty,false_or,↓reduceIte,iff_self,and_self]
  | gap _ e ih => rw [w.span_hole e];exact ih
  | @one i v t s k p a c y _ _ ih =>
    obtain ⟨l,r,m⟩ := w.prefix_same y
    rw [w.span_one f a (w.span_le p)]
    by_cases z : j = i
    · subst j
      simp only [plain,Posted.add,Function.update_self,mem_insert_self,store_same,m,
        w.span_size f p,true_or,↓reduceIte,iff_self,and_self]
    have o : j.val+2 ≠ i.val+2 := fun q => z (Fin.ext (by omega))
    simpa only [plain,Posted.add,mem_insert,z,false_or,Function.update_of_ne z,
      store_other _ _ o,l,r] using ih

/-! Passes have only two possible cell effects. A previously live cell never changes. Every changed cell has the indexed passive with its parent in the final name table. -/
theorem span_material (f : Function.Injective ρ) (g : Ranked w.guide ρ)
    (m : w.Memorized ρ base old) (p : w.Indexed old pins)
    (h : w.Passed ρ old pins N u names B v₀ p₀) (s : w.BeforeDead ρ N u)
    (j : Fin n) :
    v₀.M (w.afterHubs.ofAxis j) = u.M (w.afterHubs.ofAxis j) ∨
      w.Material ρ B old pins p₀ j (v₀.M (w.afterHubs.ofAxis j)) := by
  induction h with
  | init => exact .inl rfl
  | gap _ _ ih => exact ih.imp_right fun z => w.material_more z fun _ _ => rfl
  | @one i v t y k h a c b m₀ z ih =>
    by_cases e : (v.M (w.afterHubs.ofAxis j)).live ∨ w.afterHubs.ofAxis j ≠ w.afterHubs.ofAxis i
    · simp only [plain,w.cell_kept c b j e]
      exact ih.imp_right fun y => w.material_more y fun _ l => w.prior_store l
    push Not at e
    have r : ¬(v.M (w.afterHubs.ofAxis i)).live := by rw [← e.2];exact e.1
    have y := w.cell_start g m p (w.span_dead f h s) a c m₀ z r e.2
    exact .inr (w.material_more y fun _ l => w.prior_store l)

/-! Detect which cells change using just the old membership and the interval of primary positions. -/
def touchedIn (ρ : Fin n → ℕ) (N B : ℕ) (j : Fin n) :=
  ∃ i ∈ w.Stretch ρ N B, w.afterHubs.ofAxis j = w.afterHubs.ofAxis i

theorem span_region (f : Function.Injective ρ)
    (h : w.Passed ρ old pins N u names B v₀ p₀) (j : Fin n) :
    ((v₀.M (w.afterHubs.ofAxis j)).live ↔
      (u.M (w.afterHubs.ofAxis j)).live ∨ w.touchedIn ρ N B j) ∧
    (¬w.touchedIn ρ N B j → v₀.M (w.afterHubs.ofAxis j) = u.M (w.afterHubs.ofAxis j)) := by
  induction h with
  | init => simp [touchedIn,w.span_empty]
  | gap _ e ih =>
    unfold touchedIn at *
    rw [w.span_hole e]
    exact ih
  | @one i v t y k h a c b m z ih =>
    have r : w.touchedIn ρ N (ρ i+1) j ↔
        w.afterHubs.ofAxis j = w.afterHubs.ofAxis i ∨ w.touchedIn ρ N (ρ i) j := by
      rw [touchedIn,w.span_one f a (w.span_le h),exists_mem_insert]
      rfl
    by_cases l : w.afterHubs.ofAxis j = w.afterHubs.ofAxis i
    · have o := r.mpr (.inl l)
      exact ⟨iff_of_true (by rw [l];exact z.1) (.inr o),fun q => False.elim (q o)⟩
    simp only [r,l,false_or,plain,w.cell_kept c b j (.inr l)]
    exact ih

/-! Relate the axis-independent counter query to the old chart of active ranks, including empty intervals. -/
section
open OrderTree
variable {J α ω : ℕ} {S : Finset ℕ} {G : OrderTree.Log.Book} {σ : Fin n → Bool}

theorem stretch_filter :
    w.Stretch ρ N B = w.ranksIn.filter (fun i => N ≤ ρ i ∧ ρ i < B) := by
  ext i; simp [Stretch,ranksIn]

theorem jump_delta (d : Log.Shows J S G σ w.ranksIn ρ)
    (h : Log.Cut J G w.ranksIn ρ N α) (l : Log.Cut J G w.ranksIn ρ B ω) :
    Log.delta J G α ω = #(w.Stretch ρ N B) := by
  rw [w.stretch_filter,d.delta_count h l]

end

end NR53.Front.Look
