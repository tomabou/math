import NR53.ReserveNextPin
import NR53.ReserveCollected

/-! Filter a list into a shelf with membership flags. Each record is read once, irrespective of duplicates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}

def gather (f : ℕ → Bool) (s : Shelf) (d : Ids) :=
  NR53.Tape.fold (fun a j => if f j then enter a j else a) s d

theorem gather_spec (f : ℕ → Bool) (h : Exact s₀) (d : Ids) :
    Exact (gather f s₀ d) ∧ (gather f s₀ d).1.1 ≤ s₀.1.1+d.1 ∧
    ∀ i, hit (gather f s₀ d) i ↔ hit s₀ i ∨ occurs d i ∧ f i = true := by
  obtain ⟨m,y⟩ := d
  induction m with
  | zero =>
    refine ⟨h,le_rfl,?_⟩
    simp [gather,NR53.Tape.fold,scan,occurs]
  | succ m ih =>
    obtain ⟨a,b,g⟩ := ih
    let u := gather f s₀ (m,y)
    change u.1.1 ≤ s₀.1.1+m at b
    change ∀ i, hit u i ↔ hit s₀ i ∨ (∃ j < m, y j = i) ∧ f i = true at g
    change let v := if f (y m) then enter u (y m) else u
           Exact v ∧ v.1.1 ≤ s₀.1.1+(m+1) ∧
             ∀ i, hit v i ↔ hit s₀ i ∨ (∃ j < m+1, y j = i) ∧ f i = true
    dsimp only
    split
    next e =>
      refine ⟨a.enter _,(enter_len ..).2.trans (Nat.succ_le_succ b),fun i => ?_⟩
      rw [Exact.enter_hit (show Exact u from a),g,Nat.exists_lt_succ_right]
      grind
    next e =>
      refine ⟨a,by omega,fun i => ?_⟩
      rw [g,Nat.exists_lt_succ_right];grind

theorem clear_gather (f : ℕ → Bool) (d : Ids) (i : ℕ) :
    hit (gather f blank d) i ↔ occurs d i ∧ f i = true := by
  rw [(gather_spec f blank_exact d).2.2]
  simp [hit,blank]

/-! A list may contain stale axes, but contains every dormant member and no duplicate. Rebuilding it charges only the surviving entries and the ones removed. -/
section

structure Watching (R : Hubs D H) (A : Set (Fin n)) (v : Desk F H (Fin n)) (s : Shelf) :
    Prop where
  unique : Exact s
  inside : ∀ i, hit s i → ∃ a ∈ A, a.val = i
  required : ∀ a ∈ A, ¬(v.M (R.ofAxis a)).live → hit s a.val

def sleeping (R : Hubs D H) (A : Set (Fin n)) (v : Desk F H (Fin n)) :=
  univ.filter fun a => a ∈ A ∧ ¬(v.M (R.ofAxis a)).live

theorem Exact.tally {W : Finset (Fin n)} (q : Exact s₀)
    (l : ∀ j, hit s₀ j → ∃ a ∈ W, a.val = j) : s₀.1.1 ≤ #W := by
  have g : Set.InjOn s₀.1.2 (range s₀.1.1) :=
    fun i d j b e => q.1 i (mem_range.mp d) j (mem_range.mp b) e
  have u : (range s₀.1.1).image s₀.1.2 ⊆ W.image Fin.val := by
    intro x h
    obtain ⟨i,b,rfl⟩ := mem_image.mp h
    exact mem_image.mpr (l _ ⟨i,mem_range.mp b,rfl⟩)
  have e := (card_le_card u).trans card_image_le
  rwa [card_image_of_injOn g,card_range] at e

namespace Watching
variable (g : Watching R A v s₀)
include g

theorem size : s₀.1.1 ≤ n := by
  simpa using g.unique.tally (W:=univ) (fun i l => by
    obtain ⟨a,_,rfl⟩ := g.inside i l
    exact ⟨a,mem_univ _,rfl⟩)

theorem advance (h : ∀ k, (v.M k).live → (w.M k).live) : Watching R A w s₀ :=
  ⟨g.unique,g.inside,fun a l y => g.required a l (mt (h _) y)⟩

theorem trim (m : Implements R w₀.1.1 k v) :
    let s := gather (dormant w₀ k) blank s₀.1
    Watching R A v s ∧ s.1.1 ≤ #(sleeping R A v) := by
  have e := (gather_spec (dormant w₀ k) blank_exact s₀.1).1
  refine ⟨⟨e,?_,?_⟩,e.tally ?_⟩
  · exact fun i h => g.inside i ((clear_gather ..).mp h).1
  · exact fun i l t => (clear_gather ..).mpr ⟨g.required i l t,(m.dormant_iff i).mpr t⟩
  intro i h
  obtain ⟨j,u⟩ := (clear_gather ..).mp h
  obtain ⟨a,p,rfl⟩ := g.inside i j
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,p,(m.dormant_iff a).mp u⟩,rfl⟩
end Watching

end

/-! Two independent lists of still relevant tests, with exact accounting for replacing one of them. -/
abbrev Sides := Shelf × Shelf
def emptySides : Sides := (blank,blank)
def sideAt (u : Sides) (b : Bool) := if b then u.1 else u.2
def putSide (u : Sides) (b : Bool) (s : Shelf) : Sides :=
  if b then (s,u.2) else (u.1,s)
def sideLen (u : Sides) := u.1.1.1 + u.2.1.1
def across (c : Config F) (j : ℕ) := !(decide (j < c.2.1))

theorem side_here (u : Sides) (b : Bool) (s : Shelf) :
    sideAt (putSide u b s) b = s := by cases b <;> rfl

theorem side_there (u : Sides) (b a : Bool) (s : Shelf) (q : a ≠ b) :
    sideAt (putSide u b s) a = sideAt u a := by
  cases a <;> cases b <;> first | contradiction | rfl

theorem side_size (u : Sides) (b : Bool) (s : Shelf) :
    sideLen (putSide u b s) + (sideAt u b).1.1 = sideLen u + s.1.1 := by
  cases b <;> simp only [sideLen,putSide,sideAt,↓reduceIte,Bool.false_eq_true] <;> omega

theorem Watching.more (g : Watching R A v s₀) (a : ∀ i, i ∈ B ↔ i ∈ A ∨
    occurs d i.val ∧ f₂ i.val = true) (b : ∀ j, occurs d j → j < n) :
    Watching R B v (gather f₂ s₀ d) := by
  obtain ⟨e,_,h⟩ := gather_spec f₂ g.unique d
  refine ⟨e,?_,?_⟩
  · intro i l
    rcases (h i).mp l with m|m
    · obtain ⟨k,u,rfl⟩ := g.inside _ m
      exact ⟨k,(a _).mpr (.inl u),rfl⟩
    exact ⟨⟨i,b _ m.1⟩,(a _).mpr (.inr m),rfl⟩
  intro i l y
  exact (h _).mpr (((a i).mp l).imp_left (fun k => g.required _ k y))

theorem Watching.forward (g : Watching R A v s₀) (f : Delayed.Good E B P v)
    (h : Delayed.Chain R B P v w t) : Watching R A w s₀ := by
  apply g.advance
  intro k l
  induction h with
  | nil => exact l
  | step a d ih => exact (a.good f).live d k ih

end NR53.Reserve
