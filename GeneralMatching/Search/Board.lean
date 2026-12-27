import GeneralMatching.Core.Link

/-!
付録 B の交互森。ラベルの二欄にそれぞれ「親からの辺」と「子への辺」
または「親の番号」を格納する。外側どうしの祖先関係が整礎であることを
帰納法の形で保持する。計算に深さの配列を必要としない。
-/
namespace GM.Search
open Finset
noncomputable section

structure Board where
  R : Nodes
  g : Ends
  E : Nodes

abbrev Label := Option ℕ × Option ℕ
abbrev Paint := ℕ → Label

def start : Label := (none,none)
def out (j : ℕ) : Label := (none,some j)
def fork (e f : ℕ) : Label := (some e,some f)
def waitFor (e : ℕ) : Label := (some e,none)

def Outer (s : Paint) (i : ℕ) := (s i).1 = none
def Inner (s : Paint) (i : ℕ) := (s i).1.isSome ∧ (s i).2.isSome
def Far (s : Paint) (i : ℕ) := (s i).1.isSome ∧ (s i).2 = none

instance (s : Paint) (i : ℕ) : Decidable (Outer s i) := inferInstanceAs (Decidable (_ = _))
instance (s : Paint) (i : ℕ) : Decidable (Inner s i) := inferInstanceAs (Decidable (_ ∧ _))
instance (s : Paint) (i : ℕ) : Decidable (Far s i) := inferInstanceAs (Decidable (_ ∧ _))

def free (B : Board) (s : Paint) := B.R.filter fun i => s i = start
def light (B : Board) (s : Paint) := B.R.filter (Outer s)
def dark (B : Board) (s : Paint) := B.R.filter (Inner s)
def far (B : Board) (s : Paint) := B.R.filter (Far s)

structure Arc (B : Board) (i e j : ℕ) : Prop where
  left : i ∈ B.R
  right : j ∈ B.R
  ne : i ≠ j
  mem : e ∈ B.E
  edge : B.g.joins i e j

/-- i is the child of j, and k is its grandparent. -/
structure Hop (B : Board) (s : Paint) (i j f e k : ℕ) : Prop where
  enter : Arc B i f j
  leave : Arc B j e k
  label : s j = fork e f
  child : s i = out j
  parent : Outer s k

def Ground (B : Board) (s : Paint) :=
  ∀ P : ℕ → Prop, (∀ i ∈ B.R, s i = start → P i) →
    (∀ i j f e k, Hop B s i j f e k → P k → P i) → ∀ i ∈ B.R, Outer s i → P i

structure Forest (B : Board) (s : Paint) : Prop where
  wait : ∀ i ∈ B.R, ∀ e, s i = waitFor e → ∃ j, Arc B i e j ∧ s j = waitFor e
  pair : ∀ j ∈ B.R, ∀ e f, s j = fork e f → ∃ i k, Hop B s i j f e k
  up : ∀ i ∈ B.R, ∀ j, s i = out j → ∃ f e k, Hop B s i j f e k
  ground : Ground B s

structure Legal (B : Board) (s : Paint) (d : ℕ) : Prop extends Forest B s where
  count : (free B s).card = d

variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

@[simp] theorem mem_free : i ∈ free B s ↔ i ∈ B.R ∧ s i = start := mem_filter
@[simp] theorem mem_light : i ∈ light B s ↔ i ∈ B.R ∧ Outer s i := mem_filter
@[simp] theorem mem_dark : i ∈ dark B s ↔ i ∈ B.R ∧ Inner s i := mem_filter
@[simp] theorem mem_far : i ∈ far B s ↔ i ∈ B.R ∧ Far s i := mem_filter

theorem cases_label (r : Label) :
    r = start ∨ (∃ j, r = out j) ∨ (∃ e f, r = fork e f) ∨ (∃ e, r = waitFor e) := by
  rcases r with ⟨_|e,_|f⟩ <;> simp [start,out,fork,waitFor]

theorem outer_iff : Outer s i ↔ s i = start ∨ ∃ j, s i = out j := by
  rcases cases_label (s i) with h|⟨_,h⟩|⟨_,_,h⟩|⟨_,h⟩ <;> simp [Outer,h,start,out,fork,waitFor]

theorem inner_iff : Inner s i ↔ ∃ e f, s i = fork e f := by
  rcases cases_label (s i) with h|⟨_,h⟩|⟨_,_,h⟩|⟨_,h⟩ <;> simp [Inner,h,start,out,fork,waitFor]

theorem far_iff : Far s i ↔ ∃ e, s i = waitFor e := by
  rcases cases_label (s i) with h|⟨_,h⟩|⟨_,_,h⟩|⟨_,h⟩ <;> simp [Far,h,start,out,fork,waitFor]

theorem not_outer (h : Inner s i) : ¬ Outer s i := by
  obtain ⟨e,f,he⟩ := inner_iff.mp h
  simp [Outer,he,fork]

theorem Outer.ne_far (h : Outer s i) (q : Far s j) : i ≠ j := by
  rintro rfl
  obtain ⟨e,he⟩ := far_iff.mp q
  simp [Outer,he,waitFor] at h

theorem Inner.ne_far (h : Inner s i) (q : Far s j) : i ≠ j := by
  rintro rfl
  obtain ⟨e,he⟩ := far_iff.mp q
  simp [Inner,he,waitFor] at h

theorem Arc.symm (h : Arc B i e j) : Arc B j e i := ⟨h.right,h.left,h.ne.symm,h.mem,h.edge.symm⟩

theorem Arc.other (h : Arc B i e j) : B.g.a e + B.g.b e - i = j :=
  GM.Peel.other_eq h.edge

theorem Arc.unique (h : Arc B i e j) (h' : Arc B i e k) : j = k := h.other.symm.trans h'.other

theorem Hop.outer (h : Hop B s i j f e k) : Outer s i := outer_iff.mpr (.inr ⟨j,h.child⟩)
theorem Hop.inner (h : Hop B s i j f e k) : Inner s j := inner_iff.mpr ⟨e,f,h.label⟩
theorem Hop.child_mem (h : Hop B s i j f e k) : i ∈ light B s := mem_light.mpr ⟨h.enter.left,h.outer⟩
theorem Hop.parent_mem (h : Hop B s i j f e k) : k ∈ light B s := mem_light.mpr ⟨h.leave.right,h.parent⟩
theorem Hop.mid_mem (h : Hop B s i j f e k) : j ∈ dark B s := mem_dark.mpr ⟨h.enter.right,h.inner⟩

theorem Hop.unique {j' f' e' k' : ℕ} (h : Hop B s i j f e k) (h' : Hop B s i j' f' e' k') :
    j = j' ∧ f = f' ∧ e = e' ∧ k = k' := by
  have jj : j = j' := by simpa [out] using h.child.symm.trans h'.child
  subst j'
  have eq : e = e' ∧ f = f' := by simpa [fork] using h.label.symm.trans h'.label
  rcases eq with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,h.leave.unique h'.leave⟩

theorem Hop.same {i' f' e' k' : ℕ} (h : Hop B s i j f e k) (h' : Hop B s i' j f' e' k') :
    i = i' := by
  have eq : e = e' ∧ f = f' := by simpa [fork] using h.label.symm.trans h'.label
  rcases eq with ⟨rfl,rfl⟩
  exact h.enter.symm.unique h'.enter.symm

end
end GM.Search

