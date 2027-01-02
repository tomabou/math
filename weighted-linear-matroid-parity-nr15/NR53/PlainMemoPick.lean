import NR53.PlainRankBook

/-! A surviving part can use one saved passive from its memo, addressed by the old representative. No search in the new contact matrix is required. -/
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

def savedAt (old : Mem ℕ) (i : Fin n) :=
  w.guide.velocity i = 1 ∧ old i.val ≠ 0

def Indexed (old pins : Mem ℕ) :=
  ∀ i, w.savedAt old i → ∃ j, w.parts.ofAxis j = w.parts.ofAxis i ∧ w.savedAt old j ∧
    pins (w.guide.stage.pin i).val = j.val

theorem left_hit (g : Ranked w.guide ρ) (a : w.guide.active i₁) :
    ∃ j, w.parts.ofAxis j = w.parts.ofAxis i₁ ∧ w.guide.velocity j = 1 ∧
      w.formerHit ρ (ρ i₁) j := by
  obtain ⟨j,q,z,h,v,b,y,t⟩ := g _ a
  refine ⟨j,(w.endTime.group _ _).mpr h,v,?_⟩
  rcases y with rfl|⟨l,e,r,rfl⟩
  · exact .inl t
  · exact .inr ⟨l,e,r.trans_le (b _ a rfl),t⟩

theorem saved_pick (g : Ranked w.guide ρ) (m : w.Memorized ρ base old)
    (a : w.guide.active i₁) (z : w.BeforePart ρ (ρ i₁) i₁)
    (p : w.Indexed old pins) :
    ∃ j, w.parts.ofAxis j = w.parts.ofAxis i₁ ∧
      pins (w.guide.stage.pin i₁).val = j.val ∧ w.guide.velocity j = 1 ∧
      w.ParentCode ρ (ρ i₁) j (old j.val) := by
  obtain ⟨i,r,h,o⟩ := w.left_hit g a
  have l : w.BeforePart ρ (ρ i₁) i := by rwa [BeforePart,r]
  obtain ⟨k,t,v,_,b⟩ := m.largest _ _ l ⟨i₁,a,lt_add_one _,r.symm⟩ h o
  obtain ⟨j,w₀,⟨u,c⟩,y⟩ := p k ⟨v,b⟩
  have e := t.symm.trans r
  have h' := w₀.trans e
  rw [show w.guide.stage.pin k = w.guide.stage.pin i₁ from congrArg Subtype.val e] at y
  exact ⟨j,h',y,u,m.saved _ _ (by rwa [BeforePart,h']) ⟨i₁,a,lt_add_one _,h'.symm⟩ u c⟩

/-! Resolve a stored parent by a single old rank name. The witness is earliest among the actual posts of the prefix. -/
theorem pinned_parent (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (s : w.Stops ρ Z₀ (ρ i₁) u b) (V : w.afterHubs.Resolution)
    (l : ¬(u.M (w.afterHubs.ofAxis i₁)).live)
    (r : w.Memorized ρ base old) (p : w.Indexed old pins) (h : w.Names ρ (ρ i₁) u names) :
    ∃ j z, w.parts.ofAxis j = w.parts.ofAxis i₁ ∧
      pins (w.guide.stage.pin i₁).val = j.val ∧ w.guide.velocity j = 1 ∧
      Delayed.First w.afterData u.L u.order j (names (old j.val)) z := by
  have t := (w.state_at g m V s).1
  have d := w.before_dead t.frame (w.cut_window m t s.done) c l
  obtain ⟨j,e,y,q,k⟩ := w.saved_pick g r a d p
  have n : w.Unchanged u j := by
    intro i z _
    rw [w.survives (by rwa [e]),dot_axis]
  obtain ⟨z,t'⟩ := w.transfer_parent g m V s f h (by rwa [BeforePart,e]) q n k
  exact ⟨j,z,e,y,q,t'⟩

/-! An ordinary wake can always use the particular passive stored in the index and the referenced parent. -/
def UsesMemo (old pins names : Mem ℕ) (i : Fin n)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  ¬(u.M (w.afterHubs.ofAxis i)).live →
    ∃ j z, w.parts.ofAxis j = w.parts.ofAxis i ∧
      pins (w.guide.stage.pin i).val = j.val ∧
      v = u.wakeAt w.afterHubs j (names (old j.val)) z

theorem prepare_named (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (r : w.Memorized ρ base old) (p₀ : w.Indexed old pins) (n₀ : w.Names ρ (ρ i₁) u names)
    (cuts : w.Stops ρ Z₀ (ρ i₁) u b)
    (s : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    :
    let A := w.eligible ρ Z₀ (ρ i₁+1)
    ∃ v r, w.OrdinaryStart i₁ u v r ∧ w.UsesMemo old pins names i₁ u v ∧
      Delayed.Chain w.afterHubs A w.fixedOld u v r ∧
      w.afterHubs.permits v.M i₁ ∧ Waiting w.afterHubs A v i₁ ∧ Dormant w.afterHubs A v := by
  have d := cuts.done
  by_cases h : (u.M (w.afterHubs.ofAxis i₁)).live
  · exact ⟨u,0,.inl ⟨rfl,rfl,h⟩,(fun m => (m h).elim),.nil,w.live_allows a c s h,w.live_ready f c s d h⟩
  obtain ⟨j,z,p,o,q,l⟩ := w.pinned_parent g m f a c cuts V h r p₀ n₀
  have y : j ∈ w.eligible ρ Z₀ (ρ i₁ + 1) := by
    refine ⟨⟨i₁,a,lt_add_one _,p.symm⟩,fun k => ?_⟩
    have u := (w.guide.falls _).mpr k
    omega
  have b : ¬w.guide.active j := fun e => by have := (w.guide.falls _).mpr e;omega
  have h' : ¬(u.M (w.afterHubs.ofAxis j)).live := by rw [w.same_child c p];exact h
  exact ⟨_,1,.inr ⟨rfl,h,j,_,z,p,q,l,rfl⟩,(fun _ => ⟨j,z,p,o,rfl⟩),.step .nil (.wake y (fun k => b k.2) h' l),
    w.wake_ready f a c s d (w.before_dead s.frame (w.cut_window m s d) c h) p b l⟩

end NR53.Front.Look
