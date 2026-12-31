import NR53.SilentRankFee

/-! Filtering preserves a lower bound on how many consumed entries survive. Only lengths will be needed to recover the pointer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Head
open Finset Front Skew Skew.Hubs Skew.Hubs.Delayed
variable {F X : Type} [Field F] [DecidableEq F] {n m i j k : ℕ}
variable {d e l : Ids} {s t : Shelf} {u y : Sides} {p : Pointers}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {v w : Desk F H (Fin n)} {A B : Set (Fin n)}
open Reserve.Splice
variable {a : Front.Data F} {h : Splice.Settings F} {f f' : LineUp F} {b : Bool}

def Trimmed (d e : Ids) : Prop :=
  e.1 ≤ d.1 ∧ ∀ k < e.1, ∃ j < d.1, e.2 k = d.2 j ∧ j+e.1 ≤ k+d.1

theorem Trimmed.refl (d : Ids) : Trimmed d d := ⟨le_rfl,fun k h => ⟨k,h,rfl,le_rfl⟩⟩

theorem Trimmed.trans (h : Trimmed d e) (g : Trimmed e l) : Trimmed d l := by
  refine ⟨g.1.trans h.1,fun k m => ?_⟩
  obtain ⟨j,r,a,b⟩ := g.2 _ m
  obtain ⟨i,v,c,t⟩ := h.2 _ r
  exact ⟨i,v,a.trans c,by omega⟩

theorem Trimmed.skip {x : Mem ℕ} (h : Trimmed (n,x) d) : Trimmed (n+1,x) d := by
  refine ⟨Nat.le_succ_of_le h.1,fun i v => ?_⟩
  obtain ⟨j,r,a,l⟩ := h.2 i v
  exact ⟨j,Nat.lt_succ_of_lt r,a,Nat.le_succ_of_le l⟩

theorem Trimmed.append {x : Mem ℕ} (h : Trimmed (n,x) d) :
    Trimmed (n+1,x) (pushId (x n) d) := by
  refine ⟨Nat.succ_le_succ h.1,fun i v => ?_⟩
  change i < d.1+1 at v
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with e|rfl
  · obtain ⟨j,r,a,l⟩ := h.2 i e
    exact ⟨j,Nat.lt_succ_of_lt r,(store_other _ _ e.ne).trans a,Nat.succ_le_succ l⟩
  exact ⟨n,lt_add_one _,store_same ..,by dsimp [pushId];omega⟩

theorem gather_trimmed (q : ℕ → Bool) (d : Ids) : Trimmed d (gather q blank d).1 := by
  rcases d with ⟨n,x⟩
  induction n with
  | zero => exact ⟨le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    change Trimmed (n+1,x) (if q (x n) then enter (gather q blank (n,x)) (x n)
      else gather q blank (n,x)).1
    unfold enter
    split
    · split
      · exact ih.skip
      exact ih.append
    exact ih.skip

/-! Decrement each cursor by the length lost on its side. The unread suffix never grows from a deletion. -/
def retract (s t : Shelf) (k : ℕ) := k - (s.1.1-t.1.1)

def pullBack (u y : Sides) (p : Pointers) : Pointers :=
  (retract u.1 y.1 p.1,retract u.2 y.2 p.2)

def Filtered (u y : Sides) := ∀ b, Trimmed (sideAt u b).1 (sideAt y b).1

theorem Stamped.retract (h : Stamped R v s k) (e : Trimmed s.1 t.1) :
    Stamped R v t (Head.retract s t k) := by
  unfold Head.retract
  have z := h.1
  have r := e.1
  refine ⟨by omega,?_⟩
  intro j g
  obtain ⟨l,_,a,m⟩ := e.2 j (by omega)
  rw [a]
  exact h.2 l (by omega)

theorem pull_pointer (u y : Sides) (p : Pointers) (b : Bool) :
    pointer (pullBack u y p) b = retract (sideAt u b) (sideAt y b) (pointer p b) := by
  cases b <;> rfl

theorem pull_credit (e : Filtered u y) (p : Pointers) :
    credit y (pullBack u y p) ≤ credit u p := by
  have a : y.1.1.1 ≤ u.1.1.1 := (e true).1
  have b : y.2.1.1 ≤ u.2.1.1 := (e false).1
  unfold credit pullBack
  dsimp only [retract]
  omega

theorem fixed_pull {d e : X → Sides} {q : X → Pointers}
    (c : Fixed F d) (u : Fixed F e) (a : Fixed F q) :
    Fixed F (fun i => pullBack (d i) (e i) (q i)) :=
  (a.fst.dec (c.fst.fst.fst.dec u.fst.fst.fst)).pair
    (a.snd.dec (c.snd.fst.fst.dec u.snd.fst.fst))

/-! Side lists can only shrink during a run, as new listings occur before it. -/
theorem Filtered.refl (u : Sides) : Filtered u u := fun _ => Trimmed.refl _

theorem Filtered.trans {s : Sides} (a : Filtered u s) (b : Filtered s y) :
    Filtered u y := fun i => (a i).trans (b i)

theorem prune_filtered (u : Sides) (b : Bool) (v : ℕ → Bool) :
    Filtered u (putSide u b (gather v blank (sideAt u b).1)) := by
  intro a
  by_cases h : a = b
  · subst a
    rw [side_here]
    exact gather_trimmed ..
  rw [side_there _ _ _ _ h]
  exact Trimmed.refl _

theorem hop_filtered (d : Hop a h f f' i j) :
    Filtered f.2.2.2 f'.2.2.2 := by
  cases d with
  | ring => exact Filtered.refl _
  | drop => exact Filtered.refl _
  | @accept p d t _ _ _ =>
    let z := Splice.entryAt a h f p d
    exact prune_filtered _ (across h.1.2 (keyOf f)) (dormant z h.1.2.2.2.2)

end NR53.Reserve.Head
