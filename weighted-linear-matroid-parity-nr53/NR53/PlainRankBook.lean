import NR53.BendIndexBound
import NR53.LadderNarrowAccess
import NR53.PlainDeskDone

/-! The absence of an actual reservation suffices at this prefix. Allocations on opposite sides to still inactive passive parts are tested separately. -/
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

structure Frozen (d : Alarm.Record) (Q : Reserve.Index)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) : Prop where
  enough : w.ReadyBook Q u.L
  seed : ∃ k, Reserve.More (Reserve.seed x.1.1.1.1.1.2 d) Q k

theorem frozen_at (h : w.Buffer d β u s₁ b) : w.Frozen d s₁.2 u :=
  ⟨h.ready,_,h.lists⟩

theorem frozen_silent (e : Output π x d) (h : w.Frozen d Q u)
    (t : w.Stops ρ Z₀ N u b) (a : w.guide.active i₁)
    (z : Reserve.degree Q (i₁.val+1) = 0) :
    ¬Heard w.afterData u.L u.order i₁ := by
  obtain ⟨_,y⟩ := h.seed
  have c := w.registered_raw e y t.chain h.enough (.inl a)
  rintro ⟨t,g,r,v⟩
  rcases r with ⟨_,rfl⟩|⟨j,l,_,rfl⟩
  · exact (degree_pos (c.base (by rw [axis_dot];exact v))).ne z.symm
  · exact (degree_pos (c.used j l (by rw [axis_dot];exact v))).ne z.symm

theorem frozen_clear (e : Output π x d) (h : w.Frozen d Q u)
    (a : w.guide.active i₁) (z : Reserve.degree Q (i₁.val+1) = 0)
    (s : w.stillLate L v₀ i₁ = 0) :
    ∀ j ∈ L, ¬(v₀.M (w.afterHubs.ofAxis j)).live → (w.afterData.B *ᵥ Skew.axis F i₁) j = 0 := by
  obtain ⟨_,y⟩ := h.seed
  intro j m l
  by_contra t
  have r : Skew.axis F i₁ ⬝ᵥ w.current *ᵥ Skew.axis F j ≠ 0 := by
    change Skew.axis F i₁ ⬝ᵥ w.afterData.B *ᵥ Skew.axis F j ≠ 0
    rw [w.afterData.form.skew,axis_dot];exact neg_ne_zero.mpr t
  have v : ¬w.guide.velocity j ≤ 0 := fun m =>
    (degree_pos (w.near_cover e y (.inl a) m (w.unit_placed _) (w.unit_placed _) r).1).ne z.symm
  have p := w.guide.possible j
  have f := (Placed.touch w (w.unit_placed _) (w.unit_placed _) r).1
  have b : w.dye j = !w.dye i₁ := by
    cases l : w.dye i₁ <;> cases j' : w.dye j <;> simp_all
  exact (show 0 < w.stillLate L v₀ i₁ from card_pos.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,⟨m,by omega,b⟩,l⟩⟩).ne s.symm

/-! An old passive witness makes the precise old set of primaries available when a surviving input part wakes. -/
theorem wake_primary (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (p : w.parts.ofAxis j₁ = w.parts.ofAxis i₁) (h : ¬w.guide.active j₁)
    {t : ℕ} {z : Fin n → F} (v : Delayed.First w.afterData u.L u.order j₁ t z)
    (e : Delayed.Good V L w.fixedOld u)
    {k : Fin n} (r : w.parts.ofAxis k = w.parts.ofAxis i₁) :
    w.afterHubs.permits (wake w.afterHubs u.M j₁ t z) k ↔ w.guide.active k := by
  have z₀ := e.frame.toBook.pos v.issued
  have y : w.guide.stage.pin k = w.guide.stage.pin i₁ := congrArg Subtype.val r
  have u' : w.guide.stage.pin j₁ = w.guide.stage.pin i₁ := congrArg Subtype.val p
  have v' : w.guide.stage.level k = w.guide.stage.level i₁ :=
    by rw [← w.guide.stage.common k,y,w.guide.stage.common]
  have d : w.guide.stage.level j₁ = w.guide.stage.level i₁ :=
    by rw [← w.guide.stage.common j₁,u',w.guide.stage.common]
  have m : w.afterHubs.hub (w.afterHubs.ofAxis j₁) = w.guide.stage.pin i₁ := by
    rw [w.same_child c p]
    exact (Released.kept w.peel c).1
  have b := (w.guide.falling i₁).mpr a
  rw [← w.guide.falling j₁,Falling,u',d] at h
  unfold Falling at b
  simp only [Hubs.permits,show w.afterHubs.ofAxis k = w.afterHubs.ofAxis j₁ from
    (w.same_child c r).trans (w.same_child c p).symm,wake_here,Cell.live,z₀,true_and,m,
    ← w.guide.falling k,Falling,y,v']
  split_ifs <;> grind

/-! One old rank allows axes in exactly one input part whenever the part does not open. Its passive positions all become eligible on the first such rank. -/
theorem in_more (a : w.guide.active i₁) :
    i₁ ∈ w.eligible ρ Z₀ (ρ i₁ + 1) :=
  ⟨⟨_,a,lt_add_one _,rfl⟩,fun _ => lt_add_one _⟩

theorem new_scope_rank (f : Function.Injective ρ)
    (h : j₁ ∈ w.eligible ρ Z₀ (ρ i₁+1)) (p : j₁ ∉ w.eligible ρ Z₀ (ρ i₁)) :
    w.parts.ofAxis j₁ = w.parts.ofAxis i₁ ∧ (w.guide.active j₁ → j₁ = i₁) := by
  by_cases b : w.guide.active j₁
  · have v : ρ j₁ < ρ i₁ + 1 := h.2 b
    have u : ¬ ρ j₁ < ρ i₁ := fun r => p ⟨⟨_,b,r,rfl⟩,fun _ => r⟩
    have eq := f (show ρ j₁ = ρ i₁ by omega)
    exact ⟨congrArg w.parts.ofAxis eq,fun _ => eq⟩
  obtain ⟨l,z,g,k⟩ := h.1
  have u : ¬ρ l < ρ i₁ := fun r => p ⟨⟨l,z,r,k⟩,fun x => False.elim (b x)⟩
  have t := f (show ρ l = ρ i₁ by omega)
  exact ⟨k.symm.trans (congrArg w.parts.ofAxis t),fun e => False.elim (b e)⟩

theorem scope_local (f : Function.Injective ρ)
    (c : ¬w.opening (w.parts.ofAxis i₁))
    (h : j₁ ∈ w.eligible ρ Z₀ (ρ i₁+1))
    (r : w.afterHubs.ofAxis j₁ ≠ w.afterHubs.ofAxis i₁) :
    j₁ ∈ w.eligible ρ Z₀ (ρ i₁) := by
  by_contra p
  exact r (w.same_child c (w.new_scope_rank f h p).1)

/-! If the part was already live, increasing the cut adds exactly one possible candidate and no sleeping target. -/
theorem live_prior (s : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    (p : (u.M (w.afterHubs.ofAxis i₁)).live) :
    ¬w.BeforePart ρ (ρ i₁) i₁ := by
  have h := (s.zone.hub _ p).1
  rw [show w.parts.ofAxis (w.afterHubs.hub (w.afterHubs.ofAxis i₁)) = w.parts.ofAxis i₁ from w.hub_part i₁] at h
  exact fun e => e h

theorem live_ready (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    (d : u.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁)))
    (p : (u.M (w.afterHubs.ofAxis i₁)).live) :
    Waiting w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) u i₁ ∧
    Dormant w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) u := by
  constructor
  · intro j h l o
    have z := w.new_scope_rank f h (fun r => o (d.1 _ r l))
    apply z.2
    by_contra b
    apply o
    exact d.1 j ⟨by rw [z.1];exact not_not.mp (w.live_prior s p),fun g => False.elim (b g)⟩ l
  intro j h a
  exact d.2 _ (w.scope_local f c h (fun q => a (by rw [q];exact p))) a

/-! At a first access, the old part wakes once. Among all newly eligible axes only the current old primary needs posting. -/
section
open Skew.Hubs.EndTime

theorem wake_ready (g : Function.Injective ρ)
    (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    (d : u.Done w.afterHubs (w.eligible ρ Z₀ (ρ i₁)))
    (r : w.BeforePart ρ (ρ i₁) i₁)
    (p : w.parts.ofAxis j₁ = w.parts.ofAxis i₁) (h : ¬w.guide.active j₁)
    {t : ℕ} {z : Fin n → F} (v : Delayed.First w.afterData u.L u.order j₁ t z) :
    let u₁ := u.wakeAt w.afterHubs j₁ t z
    w.afterHubs.permits u₁.M i₁ ∧
    Waiting w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) u₁ i₁ ∧
    Dormant w.afterHubs (w.eligible ρ Z₀ (ρ i₁+1)) u₁ := by
  have k₀ := w.same_child c p
  have alone (k : Fin n) (e : k ∈ w.eligible ρ Z₀ (ρ i₁+1))
      (f : w.afterHubs.ofAxis k ≠ w.afterHubs.ofAxis j₁) :
      k ∈ w.eligible ρ Z₀ (ρ i₁) :=
    w.scope_local g c e (fun b => f (b.trans k₀.symm))
  refine ⟨(w.wake_primary a c p h v s rfl).mpr a,?_,?_⟩
  · intro j e l x
    by_cases q : w.afterHubs.ofAxis j = w.afterHubs.ofAxis j₁
    · have f := (w.parent_of_child q).trans p
      have o := (w.wake_primary a c p h v s f).mp l
      exact (w.new_scope_rank g e (fun b => r (f ▸ b.1))).2 o
    have i : w.afterHubs.permits u.M j := by
      simpa only [Delayed.Desk.wakeAt,Hubs.permits,wake_away q] using l
    exact (x (d.1 j (alone j e q) i)).elim
  · intro j e l
    have q : w.afterHubs.ofAxis j ≠ w.afterHubs.ofAxis j₁ := by
      intro h
      apply l
      simp only [Delayed.Desk.wakeAt,h,wake_here]
      exact s.frame.toBook.pos v.issued
    exact d.2 j (alone j e q) (by simpa only [Delayed.Desk.wakeAt,wake_away q] using l)

end

/-! Every later active axis in a surviving part is automatically permitted. A narrow cell would have to choose the protected hub twice. -/
theorem live_allows (a : w.guide.active i₁)
    (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    (p : (u.M (w.afterHubs.ofAxis i₁)).live) :
    w.afterHubs.permits u.M i₁ := by
  have hot : w.guide.stage.level i₁ = 2 := by
    by_contra h
    apply w.live_prior s p
    rintro ⟨j,d,l,f⟩
    exact l.ne (congrArg ρ (w.sole_cold h a d f))
  let k := w.afterHubs.ofAxis i₁
  have r : ¬w.fixedOld (u.M k).pin := (s.zone.pin _ p).2
  refine ⟨p,?_⟩
  by_cases b : (u.M k).wide
  · exact (ite_eq_left b).symm ▸ (show i₁ ≠ (u.M k).pin from
      fun z => r (z ▸ (show w.fixedOld i₁ from ⟨hot,a⟩)))
  have z : w.afterHubs.ofAxis (u.M k).pin = k := s.frame.alone k b
  have l : w.guide.stage.pin (u.M k).pin = w.guide.stage.pin i₁ :=
    congrArg Subtype.val (w.parent_of_child z)
  have h : w.guide.stage.level (u.M k).pin = 2 := by
    rw [← w.guide.stage.common (u.M k).pin,l,w.guide.stage.common,hot]
  have q : w.afterHubs.hub k = w.guide.stage.pin i₁ := (Released.kept w.peel c).1
  have v : w.guide.stage.pin (u.M k).pin = (u.M k).pin := by
    by_contra x
    exact r ⟨h,(w.guide.falling _).mp (.inl ⟨h,x⟩)⟩
  exact (s.frame.distinct _ p b (q.trans (l.symm.trans v))).elim

/-! A default rank starts with no move or one old passive activation. The statement records the exact change, not only the existence of a completion. -/
section
open Skew.Hubs.EndTime

def OrdinaryStart (i : Fin n) (u v : Delayed.Desk F w.peel.Tops (Fin n)) (r : ℕ) :=
  (r = 0 ∧ v = u ∧ (u.M (w.afterHubs.ofAxis i)).live) ∨
  (r = 1 ∧ ¬(u.M (w.afterHubs.ofAxis i)).live ∧
    ∃ j t z, w.parts.ofAxis j = w.parts.ofAxis i ∧ w.guide.velocity j = 1 ∧
      Delayed.First w.afterData u.L u.order j t z ∧ v = u.wakeAt w.afterHubs j t z)

/-! No newly eligible passive can remain asleep when its own surviving part has already been woken. Thus only an old watch-list can prevent a silent default action. -/
theorem prefix_same (h : w.OrdinaryStart i₁ u v₀ k) :
    v₀.L = u.L ∧ v₀.order = u.order ∧ v₀.next = u.next := by
  rcases h with ⟨_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem late_subset (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (p : w.afterHubs.permits v₀.M i₁) (h : w.OrdinaryStart i₁ u v₀ k)
    (side : Bool) :
    sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ (ρ i₁+1)) side) (plain v₀ i₁) ⊆
      sleeping w.afterHubs (w.lateSet (w.eligible ρ Z₀ (ρ i₁)) side) u := by
  have l : ∀ k, (u.M k).live → (v₀.M k).live := by
    rcases h with ⟨_,rfl,_⟩ | ⟨_,m,j,t,x,y,_,_,rfl⟩
    · exact fun _ => id
    exact wake_mono (by rw [w.same_child c y];exact m)
  intro j z
  obtain ⟨_,⟨a,r⟩,b⟩ := mem_filter.mp z
  have v := w.scope_local f c a (fun e => b (by rw [e];exact p.1))
  exact mem_filter.mpr ⟨mem_univ _,⟨v,r⟩,mt (l _) b⟩

theorem no_late (f : Function.Injective ρ) (c : ¬w.opening (w.parts.ofAxis i₁))
    (p : w.afterHubs.permits v₀.M i₁) (h : w.OrdinaryStart i₁ u v₀ k)
    (q : w.stillLate (w.eligible ρ Z₀ (ρ i₁)) u i₁ = 0) :
    w.stillLate (w.eligible ρ Z₀ (ρ i₁+1)) v₀ i₁ = 0 := by
  have a := card_le_card (w.late_subset (Z₀:=Z₀) f c p h (!w.dye i₁))
  exact Nat.eq_zero_of_le_zero (a.trans_eq q)

/-! Only a frozen reservation index and the fact that all prior posts are covered are used by the ordinary prefix proof. -/
theorem cut_unused (a : w.guide.active i₁)
    (p : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u) :
    ¬u.L.used i₁ := by
  intro d
  have v : i₁ ∉ w.eligible ρ Z₀ (ρ i₁) := fun q => Nat.lt_irrefl _ (q.2 a)
  exact one_ne_zero ((p.frame.sparse.lead d).symm.trans (p.zone.inside _ d _ v))

theorem frozen_more (h : w.Frozen d Q u) (v : w.OrdinaryStart i₁ u v₀ k)
    (a : w.guide.active i₁) : w.Frozen d Q (plain v₀ i₁) := by
  refine ⟨?_,h.seed⟩
  rintro j (rfl|l)
  · exact .inl a
  apply h.enough j
  rw [← (w.prefix_same v).1]
  exact l

end

end NR53.Front.Look
