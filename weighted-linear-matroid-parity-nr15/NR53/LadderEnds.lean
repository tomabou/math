import NR53.LadderRemain
import NR53.DelayedClose
import NR53.DelayedSealed
import NR53.DelayedColor
import NR53.ProjectIssues

/-! The whole old rank scope is closed under taking the hub of a child. This avoids constructing a witness subset of grant pairs in the code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

theorem hub_part (i : Fin n) :
    w.parts.ofAxis (w.peel.hubs.hub (w.peel.hubs.ofAxis i)) = w.parts.ofAxis i :=
  (w.reveals.below _).trans (w.peel.belongs i)

theorem hub_due (a : w.guide.active j) (v : w.parts.ofAxis j = w.parts.ofAxis i)
    (u : w.guide.active (w.peel.hubs.hub (w.peel.hubs.ofAxis i))) :
    j = w.peel.hubs.hub (w.peel.hubs.ofAxis i) := by
  have p := w.hub_part i
  by_cases h : w.opening (w.parts.ofAxis i)
  · have e : w.parts.hub (w.parts.ofAxis j) = j := w.returns.sole (i:=j) (v.symm ▸ h : w.opening (w.parts.ofAxis j)) a
    have f : w.parts.hub (w.parts.ofAxis (w.peel.hubs.hub (w.peel.hubs.ofAxis i))) = w.peel.hubs.hub (w.peel.hubs.ofAxis i) := w.returns.sole (i:=w.peel.hubs.hub (w.peel.hubs.ofAxis i)) (by change w.opening (w.parts.ofAxis (w.peel.hubs.hub (w.peel.hubs.ofAxis i))); rwa [p]) u
    rw [v] at e
    rw [p] at f
    exact e.symm.trans f
  rw [show w.peel.hubs.hub (w.peel.hubs.ofAxis i) = w.parts.hub (w.parts.ofAxis i) from w.reveals.keep i h] at u ⊢
  rcases w.endTime.toOriented.star (b:=w.parts.ofAxis i) ⟨j,v,a⟩ with g|g
  · exact ((g _ (w.parts.own _)).mp u rfl).elim
  exact (g _ v).mp a

theorem scope_hubs : Delayed.HubsIn w.peel.hubs (scope w.guide w.parts ρ N) := by
  rintro i ⟨⟨j,a,q,p⟩,_⟩
  refine ⟨⟨j,a,q,p.trans (w.hub_part i).symm⟩,fun h => ?_⟩
  rwa [← w.hub_due a p h]

theorem scope_grow (d : m ≤ N) : scope w.guide w.parts ρ m ⊆ scope w.guide w.parts ρ N := by
  rintro i ⟨⟨j,a,q,p⟩,h⟩
  exact ⟨⟨j,a,q.trans_le d,p⟩,fun v => (h v).trans_le d⟩

end

/-! Grant a whole old rank scope. The timetable witnesses its span, but cannot affect the grant flags or the program. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}

abbrev afterData :=
  (trimmed w.peel.family (hopBack x).1.1.1.2).inputRow
    (eqRow w.peel.family (hopBack x).1.1)

abbrev afterHubs : Hubs w.afterData w.peel.Tops :=
  startHubs w.peel.hubs (hopBack x).1.1

def eligible (ρ : Fin n → ℕ) (_Z : Fin n → Finset w.peel.Free) (N : ℕ) :=
  scope w.guide w.parts ρ N

theorem eligible_allows (s : w.Timetable ρ Z) :
    Allows w.peel.hubs (w.eligible ρ Z N) (grants w.guide ρ Z N) :=
  w.allowed s

theorem eligible_grow (d : m ≤ N) : w.eligible ρ Z m ⊆ w.eligible ρ Z N :=
  w.scope_grow d

theorem eligible_zero : w.eligible ρ Z 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨_,_,a,_⟩,_⟩
  exact Nat.not_lt_zero _ a

theorem eligible_in (_s : w.Timetable ρ Z) :
    w.eligible ρ Z N ⊆ scope w.guide w.parts ρ N :=
  Set.Subset.refl _

theorem eligible_hubs : HubsIn w.afterHubs (w.eligible ρ Z N) :=
  w.scope_hubs

theorem cut_window {wRes : w.afterHubs.Resolution} (s : w.Timetable ρ Z)
    (g : Good wRes (w.eligible ρ Z N) w.fixedOld u)
    (d : u.Done w.afterHubs (w.eligible ρ Z N)) :
    w.Window ρ N u.L :=
  w.window s (w.eligible_in s) (w.eligible_allows s) (g.quiet d)

end

/-! There are at most n cuts before the final release. Compressing a ranking by its order type preserves the old parent condition. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}

def compact (ρ : Fin n → ℕ) (i : Fin n) :=
  (univ.filter fun j => ρ j < ρ i).card

omit w in
theorem compact_lt (ρ : Fin n → ℕ) (i : Fin n) : compact ρ i < n := by
  have e : univ.filter (fun j => ρ j < ρ i) ⊂ univ :=
    ⟨filter_subset _ _,fun u => (mem_filter.mp (u (mem_univ i))).2.false⟩
  simpa [compact] using card_lt_card e

omit w in
theorem compact_strict (a : ρ i < ρ j) : compact ρ i < compact ρ j := by
  apply card_lt_card
  exact ⟨fun _ l => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp l).2.trans a⟩,
    fun t => (mem_filter.mp (t (mem_filter.mpr ⟨mem_univ i,a⟩))).2.false⟩

omit w in
theorem compact_inj (v : Function.Injective ρ) : Function.Injective (compact ρ) := by
  intro i j h
  rcases lt_trichotomy (ρ i) (ρ j) with t|t|t
  · exact ((compact_strict t).ne h).elim
  · exact v t
  · exact ((compact_strict t).ne h.symm).elim

theorem compress (g : Ranked w.guide ρ) : Ranked w.guide (compact ρ) := by
  intro i a
  obtain ⟨j,m,z,u,p,l,h,t⟩ := g i a
  rcases h with rfl|⟨k,d,b,rfl⟩
  · exact ⟨j,0,_,u,p,fun _ _ _ => Nat.zero_le _,.inl rfl,t⟩
  exact ⟨j,compact ρ k+1,_,u,p,fun i y e =>
    compact_strict (b.trans_le (l i y e)),.inr ⟨k,d,Nat.lt_succ_self _,rfl⟩,t⟩

end

/-! Every surviving old part with an earlier active rank already contains a confirmed coordinate. A dormant survivor is therefore outside the preceding prefix. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}

theorem former (a : w.guide.active i) (c : ¬w.opening (w.parts.ofAxis i)) (z : Fin n → F) :
    w.project z i = z i := by
  change (if w.guide.active i then (w.peel.tight w.mid).lift z i else 0) = _
  rw [ite_eq_left a,w.peel.kept w.mid i c]

theorem same_child (c : ¬w.opening (w.parts.ofAxis i))
    (g : w.parts.ofAxis j = w.parts.ofAxis i) :
    w.afterHubs.ofAxis j = w.afterHubs.ofAxis i := by
  have a : w.afterHubs.ofAxis j ∈ {k | w.peel.boss k = w.parts.ofAxis i} :=
    (w.peel.belongs j).trans g
  have b : w.afterHubs.ofAxis i ∈ {k | w.peel.boss k = w.parts.ofAxis i} :=
    w.peel.belongs i
  rw [w.reveals.one_slot c,Set.mem_singleton_iff] at a b
  exact a.trans b.symm

theorem live_member {wRes : w.afterHubs.Resolution} (fr : Delayed.Frame wRes M A σ)
    (win : w.Window ρ N A) (a : w.guide.active i)
    (c : ¬w.opening (w.parts.ofAxis i)) (h : ρ i < N) :
    (M (w.afterHubs.ofAxis i)).live := by
  obtain ⟨j,d,t⟩ := win.represents a h
  rw [w.former a c] at t
  rw [fr.inner _ d _ t]; exact (fr.permits _ d).1

theorem before_dead {wRes : w.afterHubs.Resolution} (fr : Delayed.Frame wRes M A σ)
    (win : w.Window ρ N A) (c : ¬w.opening (w.parts.ofAxis i))
    (h : ¬(M (w.afterHubs.ofAxis i)).live) : w.BeforePart ρ N i := by
  rintro ⟨j,a,r,g⟩
  exact h (by rw [← w.same_child c g]; exact w.live_member fr win a (by rwa [g]) r)

end

end Look

end NR53.Front
