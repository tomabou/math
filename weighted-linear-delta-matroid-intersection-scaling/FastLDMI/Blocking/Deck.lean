import FastLDMI.Blocking.Pins

/-!
The local layout uses one visible and one private position for each
slot. Only source and entrance slots have address dictionaries. Exits
are ordinary list entries, with no key or comparison on their payload.
-/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} [DecidableEq U] [Fintype U]
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}


inductive Role (E : Type) where
  | source
  | step (k : ℕ)
  | out (k : ℕ) (token : Option E)

abbrev Slot (V E : Type) := V × Role E

structure Deck (V E U : Type) where
  read : U → Option (Slot V E × Bool)
  mate : U → U
  atStep : V → ℕ → U
  origin : V → Option U

namespace Deck

variable {q : Deck V E U} {b : Bool}


def defined (q : Deck V E U) (c : V) (r : Role E) (i : U) :=
  q.read i = some ((c,r),false)

structure Good (q : Deck V E U) (S B : Finset V) (n : V → ℕ) (L : V → List (ℕ × E)) :
    Prop where
  invol : ∀ i, q.mate (q.mate i) = i
  flip : ∀ ⦃i u b⦄, q.read i = some (u,b) → q.read (q.mate i) = some (u,!b)
  origin : ∀ ⦃c i⦄, q.origin c = some i ↔ q.defined c .source i
  src : ∀ ⦃c i⦄, q.defined c .source i → c ∈ S
  complete : ∀ ⦃c⦄, c ∈ S → ∃ i, q.defined c .source i
  entrance : ∀ ⦃c k i⦄, q.defined c (.step k) i ↔ c ∈ B ∧ k < n c ∧ i = q.atStep c k
  exit : ∀ ⦃c k e i⦄, q.defined c (.out k e) i →
    c ∈ B ∧ k < n c ∧ (e = none ∨ ∃ z, e = some z ∧ (k+1,z) ∈ L c)
  blank : ∀ ⦃c⦄, c ∈ B → ∀ ⦃k⦄, k < n c → ∃ i, q.defined c (.out k none) i
  offer : ∀ ⦃c⦄, c ∈ B → ∀ t ∈ L c, ∃ i, q.defined c (.out (t.1-1) (some t.2)) i

def selector (q : Deck V E U) : Selector U where
  X := univ.filter (fun i => ∃ c k, q.defined c (.step k) i)
  Y := univ.filter (fun i => ∃ c k e, q.defined c (.out k e) i)
  head i := match q.read i with
    | some ((c,.out k _),false) => q.atStep c k
    | _ => i

def ladder (q : Deck V E U) (B : Finset V) (n : V → ℕ) : Ladder V U where
  q := q.selector
  blocks := B
  depth := n
  atStep := q.atStep
  sources := univ.filter (fun i => ∃ c, q.defined c .source i)
  inherited := q.origin

omit [DecidableEq U] in
theorem x_iff : i ∈ q.selector.X ↔ ∃ c k, q.defined c (.step k) i := by simp [selector]

omit [DecidableEq U] in
theorem y_iff : i ∈ q.selector.Y ↔ ∃ c k e, q.defined c (.out k e) i := by simp [selector]

omit [DecidableEq U] in
theorem src_iff : i ∈ (q.ladder B n).sources ↔ ∃ c, q.defined c .source i := by simp [ladder]

omit [DecidableEq U] in
theorem head (h : q.defined c (.out k e) i) : q.selector.head i = q.atStep c k := by
  simp [selector,show q.read i = _ from h]

omit [DecidableEq U] in
theorem pick (h : q.defined c (.out k e) i) : (q.ladder B n).Pick c k i :=
  ⟨y_iff.mpr ⟨_,_,_,h⟩,head h⟩

theorem visible (h : i ∈ q.selector.base) : ∃ u, q.read i = some (u,false) := by
  rcases mem_union.mp h with m|m
  · obtain ⟨_,_,a⟩ := x_iff.mp m; exact ⟨_,a⟩
  obtain ⟨_,_,_,a⟩ := y_iff.mp m; exact ⟨_,a⟩

theorem front (h : i ∈ (q.ladder B n).ordinary) : ∃ u, q.read i = some (u,false) := by
  rcases mem_union.mp h with m|m
  · obtain ⟨_,a⟩ := src_iff.mp m; exact ⟨_,a⟩
  exact visible m

omit [DecidableEq U] [Fintype U] in
theorem same {r s : Role E} (h : q.defined c r i) (b : q.defined x s i) :
    c = x ∧ r = s := Prod.mk.inj (Prod.mk.inj (Option.some.inj
      (Eq.trans (show q.read i = _ from h).symm b))).1


namespace Good

variable (r : Good q S B n L)
include r


omit [DecidableEq U] in
theorem whereX (s : (q.ladder B n).Stage c k) : q.defined c (.step k) (q.atStep c k) :=
  r.entrance.mpr ⟨s.1,s.2,rfl⟩

omit [DecidableEq U] in
theorem apart (s : (q.ladder B n).Stage c k) (t : (q.ladder B n).Stage x a)
    (w : q.atStep c k = q.atStep x a) : c = x ∧ k = a := by
  have z := r.whereX s
  rw [w] at z
  exact (same z (r.whereX t)).imp_right Role.step.inj

omit [DecidableEq U] in
theorem leaving (s : (q.ladder B n).Stage c k) (t : (q.ladder B n).Pick c k i) :
    ∃ e, q.defined c (.out k e) i := by
  obtain ⟨x,a,e,w⟩ := y_iff.mp t.1
  obtain ⟨m,n',_⟩ := r.exit w
  obtain ⟨rfl,rfl⟩ := r.apart (c:=x) (k:=a) ⟨m,n'⟩ s ((head w).symm.trans t.2)
  exact ⟨_,w⟩

theorem pins : (q.ladder B n).Pins q.mate where
  invol := r.invol
  privateSlot := by
    intro i m b
    obtain ⟨u,a⟩ := visible m
    obtain ⟨v,c⟩ := visible b
    simp [r.flip a] at c
  external := by
    rw [disjoint_left]
    intro i a k
    obtain ⟨c,h⟩ := src_iff.mp a
    rcases mem_union.mp k with m|m
    · rcases mem_union.mp m with w|w
      · obtain ⟨_,_,b⟩ := x_iff.mp w
        cases (same h b).2
      obtain ⟨_,_,_,b⟩ := y_iff.mp w
      cases (same h b).2
    obtain ⟨j,m',rfl⟩ := mem_image.mp m
    obtain ⟨_,p⟩ := visible m'
    unfold defined at h
    simp [r.flip p] at h
  disjoint := by
    rw [disjoint_left]
    intro i a b
    obtain ⟨_,_,v⟩ := x_iff.mp a
    obtain ⟨_,_,_,w⟩ := y_iff.mp b
    cases (same v w).2
  inX := by
    intro i a
    obtain ⟨c,k,_,w⟩ := y_iff.mp a
    obtain ⟨m,k',_⟩ := r.exit w
    exact x_iff.mpr ⟨c,k,r.entrance.mpr ⟨m,k',head w⟩⟩
  whereX := fun _ _ s => x_iff.mpr ⟨_,_,r.whereX s⟩
  allX := by
    intro i m
    obtain ⟨c,k,a⟩ := x_iff.mp m
    obtain ⟨c',s,w⟩ := r.entrance.mp a
    exact ⟨_,_,⟨c',s⟩,w.symm⟩
  apartX := fun _ _ _ _ s t e => r.apart s t e
  tip := fun _ _ _ m => src_iff.mpr ⟨_,r.origin.mp m⟩
  unique := fun _ _ _ _ _ a b => (same (r.origin.mp a) (r.origin.mp b)).1

omit [DecidableEq U] in
theorem gaps : (q.ladder B n).NoGaps := by
  intro c k s
  obtain ⟨i,h⟩ := r.blank s.1 s.2
  exact ⟨_,pick h⟩

end Good
end Deck
end
end FastLDMI.Blocking
