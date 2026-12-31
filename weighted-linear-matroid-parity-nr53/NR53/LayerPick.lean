import NR53.LayerRead
import NR53.LayerReal

/-! At the terminal snapshot of a round that separates a dummy pair,
the tip has the same height as the current predecessor of the bud. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
section
open UMP.HI UMP.HI.Config UMP.HI.Model Finset
variable {V F : Type} {s t : UMP.HI.State V F} {c : Config V}
  {x y b : V} {k j : ℕ} {H K : Finset V} {mask : V → Bool}
variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {P : UMP.HI.State V F → Prop} {E : Finset (V × V)}
    {A : V → V → F}

theorem Tracker.pending (m : Tracker c A) (done : c.before A k = .done s)
    {e : V × V} (d : e ∈ s.dummy)
    (un : s.known e.2 = true → s.labeled e.2 = false) :
    Pending s e.2 ∧ s.labeled e.1 = true ∧ c.height s e.1 = c.height s (s.parent e.2) := by
  obtain ⟨P,E,a,p,u,j⟩ := m.exists_tree
  have h := ((u s (a.stop j m.support done).1.good).known _ d).2
  have n := un h
  obtain ⟨l,e⟩ := (a.stamped p j m.support done).dummy _ d
  refine ⟨⟨h,n⟩,l,?_⟩
  rcases e with ⟨_,_,_,eq⟩|⟨y,_⟩
  · exact eq
  · exact Bool.noConfusion (n.symm.trans y)

/-! A disclosed endpoint keeps its height from a completed round through
the final partial round. This does not require persistence of parent pointers. -/
theorem preserves_label (step : c.model.Mutation P s k t)
    (m : s.labeled b = true) : t.labeled b = true := by
  cases step with
  | @grow i j x y =>
    change (c.discover s k x y _).labeled b = true
    unfold Config.discover
    split <;> simp [Config.instant,UMP.HI.State.join,Config.lower,
      UMP.HI.State.pivot,Config.prepare,m]
  | @blossom h i j x y =>
    change (c.merge s k x y).labeled b = true
    unfold Config.merge
    split
    · exact m
    · split
      · split
        · exact m
        · simp [Config.insertArm,UMP.HI.State.join,UMP.HI.State.install,
            UMP.HI.State.pivot,m]
      · simp [Config.reuse,UMP.HI.State.join,UMP.HI.State.install,m]

theorem stable {f g : Model.Frame V F}
    (step : Model.Frame.Move c.model s f k g) : f.Stable g.o := by
  cases step with
  | grow _ h => exact h
  | reuse _ _ _ h => exact h
  | pivot _ _ _ h => exact h

theorem Tracker.rigid (q : Tracker c A) (e : c.before A k = .done s)
    (m : s.labeled x = true) :
    let t := (c.before A (k+1)).state
    t.labeled x = true ∧ c.height t x = c.height s x := by
  obtain ⟨P,_,a,_,_,init⟩ := q.exists_tree
  let I := fun t : UMP.HI.State V F => c.Facts k t ∧ t.labeled x = true ∧ c.height t x = c.height s x
  have keep (Q : UMP.HI.State V F → Prop) (w : c.SearchTree Q) : c.model.Preserve Q k I := by
    intro r t step u
    obtain ⟨facts,g⟩ := w.transition step u.1
    exact ⟨facts,preserves_label step u.2.1,(stable g x u.2.1).trans u.2.2⟩
  exact (q.carry e (I := I) ⟨(a.stop init q.support e).2.1,m,rfl⟩ keep).2

theorem Tracker.constant (q : Tracker c A) (l : j ≤ k)
    (done : ∀ i < k, c.before A i = .done (c.before A i).state)
    (m : (c.before A j).state.labeled x = true) :
    (c.before A k).state.labeled x = true ∧
    c.height (c.before A k).state x = c.height (c.before A j).state x := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero l;exact ⟨m,rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le l with e|w
    · rw [← e];exact ⟨m,rfl⟩
    obtain ⟨a,b⟩ := ih (by omega) (fun i u => done i (by omega))
    have r := q.rigid (done k (by omega)) a
    exact ⟨r.1,r.2.trans b⟩

end

/-! A positive membership tag reconstructs a pending bud and hence the
tip price, using just the recorded predecessor and its bucket number. -/
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse.Heads
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}
variable {q₀ : Node z.1.pairs z.1.rows (reserve z) × Node z.1.pairs z.1.rows (reserve z)}

theorem pick_ok (c : Simulation F) (h : Tall z d) (v : k < d/2)
    (m : q₀ ∈ (frameAt z (d/2+1)).dummy)
    (same : belongs (file c z d) k (ident q₀.1) = ident q₀.2+1) :
    label (pairsAt z.1 z.2) (unitsAt z.1 z.2) (frameAt z (d/2+1)) (d/2) q₀.1 =
      (viaParent (shelf (file c z d).2.1 k) (ident q₀.2) : ℤ) := by
  let n := reserve z
  let Z := unitsAt z.1 z.2
  let B := cfg (pairsAt z.1 z.2) Z n
  let A := fill (initial z) (n+1)
  let b := ident q₀.2
  let H := part (pos z.1.pairs z.1.rows n) (extract c z d (k+1)) b
  have l : q₀.1 ∈ H := in_part.mpr same
  have g := extracted c h
  have t := ((g.groups _ v H).mpr ⟨⟨_,l⟩,b,rfl⟩)
  have u := c.stored h v.le
  have eq (x) : x ∈ H ↔ (frameAt z (k+1)).block x = q₀.2 ∧ x ≠ q₀.2 := by
    have nm (x) : x ∈ H ↔ B.real q₀.2 = false ∧
        (frameAt z (k+1)).block x = q₀.2 ∧ x ≠ q₀.2 := by
      unfold H
      rw [in_part,extract,marks_succ _ v]
      exact named_iff u _ _
    exact (nm x).trans (and_iff_right ((nm _).mp l).1)
  have ht := g.series.live_iff.mpr ⟨k,v,(g.series.rungs _ v _).mp t⟩
  have cap := Nat.le_add_right (2*z.1.pairs) z.1.rows
  have q := tracker (initial z) cap
  have done : ∀ j < d/2+1, B.before A j = .done (frameAt z j) :=
    fun j hj => clear_at h (Nat.le_of_lt_succ hj)
  have w := done (k+1) (by omega)
  obtain ⟨e,p,_,hi,out⟩ := q.bud w t.1 eq
  have sub := q.incl (by omega : k+1 ≤ d/2+1) done
  have out' : q₀.2 ∉ H := fun a => ((eq _).mp a).2 rfl
  obtain rfl := unique (divides h H ht) (sub p) m (fun a => out (a.mp hi)) (fun a => out' (a.mp l))
  have s := status_at z (k+1)
  have j := source s
  have fixed : (frameAt z (k+1)).block e.2 = e.2 := by
    have r := j.1.2.2.fixed e.1
    rwa [((eq _).mp hi).1] at r
  obtain ⟨pn,lb,hgt⟩ := q.pending w p (fun a => j.2.2.2.name _ a fixed)
  obtain ⟨lab,et⟩ := q.constant (by omega : k+1 ≤ d/2+1) done lb
  change (frameAt z (d/2+1)).labeled e.1 = true at lab
  rw [label_old _ _ _ lab]
  exact congrArg (fun i : ℕ => (i:ℤ)) (et.trans (hgt.trans (parent_eq u s cap fixed pn).symm))

end

end NR53.Ordinary.HI.Capture
