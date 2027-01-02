import NR53.FirecrestBook
import NR53.BookRoot
import NR53.GroupFixed
import NR53.GrebeFixed
import NR53.FirecrestDimension
import NR53.QuailEntry
import NR53.PackCover
import NR53.DeckDirectory
import NR53.QuailFit
import NR53.InitLabPeriodServed
import NR53.BookEdges
import NR53.BookOrigin

/-! At the top of the forest the ordinary answer selects the slots. The shortest-search output cannot affect this mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Force
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {F U H : Type} [Field F] [DecidableEq F] {a : Argument F}
  {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ} {T : Finset U}
  {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {Z : Finset (Fin (size a))} {B : H → Set (Fin (count a))}
  {A : Form F (Fin (size a) → F)} {cost : Fin (count a) → ℤ}
  {m N d : ℕ} {w : H → ℕ} {δ β : ℝ}

theorem root_short (e : (sheet a).1 = size a)
    (q : ∀ i < size a, (selector a i).1 = 0) : shortPage a = slate a := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i < (sheet a).1
  · change (refresh a (heavy a).base.answer (testRow a)).2 i =
      (refresh a (heavy a).run (testRow a)).2 i
    rw [axis_at h,axis_at h]
    simp [axis,chosen,q i (h.trans_eq e)]
  simp only [shortPage,shortData,slate,data,refresh]
  rw [tab_out _ _ (not_lt.mp h),tab_out _ _ (not_lt.mp h)]

/-! One description of a populated top page for arbitrary pair tags and an arbitrary singleton set. -/
section

structure Crown (a : Argument F) {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H)
    (S : Set H) (π σ : Fin (size a) → ℤ) (Z : Finset (Fin (size a))) (T : Finset U)
    (A : Form F (Fin (size a) → F)) (Q : H → Tagged F (Fin (size a)) (Fin (count a)))
    (cost : Fin (count a) → ℤ) (B : H → Set (Fin (count a))) : Prop where
  table : RootFit (sheet a) R S Z T (input a).data
  labels : Typed (sheet a) R S π σ
  first : root a = true
  zero : ∀ i < size a, (selector a i).1 = 0
  price : Groups.Prices R S π σ A Q cost B

namespace Crown
variable (v : Crown a R S π σ Z T A Q cost B)
include v

theorem shape : RootFit (shortPage a) R S Z T (heavy a).data := by
  rw [root_short v.table.dim v.zero]
  exact root_table v.table v.first v.zero

theorem ready [Nonempty (Main Z ↥T)] :
    Pins.Job (shortPage a) (targets R T π σ Q) (tips R T) (heavy a).data (count a)
      (pivot a) (Groups.Result Q S Z π σ A cost) :=
  v.shape.job (typed v.labels) v.price _

end Crown

end

/-! Count the two sides exactly and reserve the nonlinear fee only once, using the tags of the actual output. -/
section
open scoped Classical

namespace Crown
variable (v : Crown a R S π σ Z T A Q cost B)

include v

theorem sizes : (shortPage a).n true + (shortPage a).n true = Z.card + 2*T.card ∧
    (shortPage a).n false = (shortPage a).n true := by
  simpa only [Fintype.card_coe] using (v.shape.fixed (Q:=Q) (typed v.labels)).width

theorem budget : Groups.Distributes (shortPage a) (targets R T π σ Q)
    (tips R T) (heavy a).data (count a) 0 := by
  have y := v.shape.fixed (Q:=Q) (typed v.labels)
  refine y.distributes (tag:=fun i : ↥T => R.tag i) (Q:=Q) ?_
    (distinct_tag (port_inj v.shape.valid)) (fun i => v.shape.inside _ i.property)
    (fun _ _ => rfl) v.price.fees v.price.dis
  intro i
  have e : Pool.chosen (count a) Substitute.Pool.noneChosen = ∅ := by
    ext; simp [Substitute.Pool.noneChosen]
  change Q _ (Pool.chosen (count a) Substitute.Pool.noneChosen) 0 0 1 1
  rw [e]
  exact v.price.blank _ (v.shape.inside _ i.property)

end Crown

/-! Turn the selected ordinary support into an active entry with the width of its actual square prepaid. -/
section

structure Capacity (a : Argument F) {D : Skew.Family F (Fin (size a)) U}
    (R : Hubs D H) (T : Finset U) (m N d : ℕ) (w : H → ℕ) : Prop where
  pos : 0 < m
  width : m ≤ N
  labels : count a ≤ N
  axes : size a ≤ N
  depth : d+1 ≤ initial a
  budget : ∑ i : ↥T, w (R.tag i.val) ≤ m
  fuel : m ≤ initial a
  rows : ∃ L : Finset (Fin (size a)), L.card ≤ m ∧
    ∀ i : Fin (size a), (sheet a).row i.val = true → i ∈ L
  full : ∃ g, input a = Packing.blankHead g
  pointer : branch a = true

namespace Crown
variable [Nonempty (Main Z ↥T)] (v : Crown a R S π σ Z T A Q cost B)
  (h : Capacity a R T m N d w)

def entry : Upper.Entry F where
  raw := a
  data := shortData a
  claim := Groups.Result Q S Z π σ A cost
  rows := m
  width := N
  depth := d+1
  prepaid := (shortPage a).n true
  degree := 0
  V := ↥T
  c := targets R T π σ Q
  tip := tips R T
  amount i := w (R.tag i.val)
  positive := Nat.succ_pos _
  limit := h.depth
  job := v.ready
  actual := v.budget
  fits := h.budget

end Crown

end

/-! Bound both the selected row slots and all of their candidate positions by the rows of the root. -/
theorem rows_bound (x : Deck) {L : Finset ℕ} (l : L.card ≤ m)
    (p : ∀ i < x.1, x.row i = true → i ∈ L) (t : x.Distinct) :
    x.n true ≤ m ∧ x.t true ≤ m+m := by
  have s (i : Fin (x.n true)) : x.atSlot true i.val ∈ L := by
    obtain ⟨d,_,u⟩ := Deck.taken i.isLt
    exact p _ d u
  let j := fun i : Fin (x.n true) => (⟨_,s i⟩ : ↥L)
  have u : Function.Injective j := fun i k e => Fin.ext
    ((enumerate_spec (x.take true) x.1).inject _ i.isLt _ k.isLt (congrArg Subtype.val e))
  have h : x.n true ≤ L.card := by simpa using Fintype.card_le_of_injective _ u
  have r : x.t true ≤ L.card+x.n true := by
    apply t.count
    intro i e v
    obtain ⟨k,y,_⟩ := Deck.row_of_tail e v
    exact p _ k y
  exact ⟨h.trans l,r.trans (Nat.add_le_add l (h.trans l))⟩

end

/-! The active row count includes every candidate even when the successful submatrix is very narrow. -/
namespace Crown
variable [Nonempty (Main Z ↥T)] (v : Crown a R S π σ Z T A Q cost B)
  (h : Capacity a R T m N d w)

theorem fit : (v.entry h).Fit := by
  have s := v.shape
  have dim : (shortPage a).1 = size a := s.dim
  have q := (s.fixed (Q:=Q) (typed v.labels)).toSites.distinct
  obtain ⟨L,l,r⟩ := h.rows
  have b (j : ℕ) (e : j < (shortPage a).1) (t : (shortPage a).row j = true) :
      j ∈ L.image Fin.val := by
    let i : Fin (size a) := ⟨j,e.trans_eq dim⟩
    have y : (shortPage a).row i.val = (sheet a).row i.val := position v.table.dim.ge i
    exact mem_image.mpr ⟨i,r i (y.symm.trans t),rfl⟩
  obtain ⟨rn,rt⟩ := rows_bound _ (card_image_le.trans l) b q
  have k := q.size false
  have p := h.width
  have u := h.axes
  have d₁ := h.fuel
  have z := v.sizes.2
  refine ⟨⟨h.pos,h.width,z,?_,?_,?_⟩,h.labels,?_,h.axes,?_,?_⟩
  · change (shortPage a).n true + (shortPage a).n true ≤ 8*m
    omega
  · change (shortPage a).t true ≤ 8*m
    omega
  · change (shortPage a).t false ≤ 8*N
    omega
  · change (shortPage a).1 ≤ N+2
    omega
  · change (shortPage a).n true ≤ 8*initial a
    omega
  exact Nat.le_succ_of_le (le_max_left _ _)

/-! A root with a supplied ordinary mask uses a constant-size auxiliary search page and keeps the original grid. -/
theorem loaded : (v.entry h).Loaded := by
  have n : pending a ≠ true := by simp [pending,v.first]
  have l := stable n
  have y : 0 < N := h.pos.trans_le h.width
  obtain ⟨g,u⟩ := h.full
  have f : (heavy a).c = 1 := by
    change (input a).c = _
    rw [u]; rfl
  have k : (heavy a).d = 1 := by
    change (input a).d = _
    rw [u]; rfl
  have j : (heavy a).b = 0 := by
    change (input a).b = _
    rw [u]; rfl
  have i : (heavy a).a = 0 := by
    change (input a).a = _
    rw [u]; rfl
  have s : Heavy.FullSize (heavy a) := by
    unfold heavy update
    rw [u]
    exact ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
      fun _ r => False.elim (Nat.not_lt_zero _ r)⟩,fun t => False.elim (Nat.not_lt_zero _ t.isLt)⟩
  change Upper.Entry.Loaded _
  refine ⟨?_,fun t => (n t).elim,?_,?_,?_,?_,?_⟩
  · exact congrArg shortData l.symm
  · change size (loadPage a) ≤ N
    rw [l]
    exact h.axes
  · change (sheet (loadPage a)).1 ≤ N+2
    rw [l,v.table.dim]
    exact h.axes.trans (Nat.le_add_right ..)
  · change Heavy.FullSize (heavy (loadPage a))
    rwa [l]
  · change (heavy (loadPage a)).fullRows ≤ 8*m
    rw [l,Heavy.fullRows,f,i]
    have := h.pos
    omega
  change (heavy (loadPage a)).fullWidth ≤ 10*N
  rw [l,Heavy.fullWidth,Heavy.fullRows,f,i,k,j]
  omega

end Crown

/-! Pass the actual direction test to the stored root of each active block, preserving the global tags, the physical pointer and the test normalization. -/
section
open scoped Classical
open NR53.Branched.Rescan.Period
variable {p₀ : Solver F}

section

def Children (δ : ℝ) (p₀ : Solver F) (β : ℝ) (N d : ℕ)
    (a : Argument F) {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H)
    (S : Set H) (π σ : Fin (size a) → ℤ) (Q : H → Tagged F (Fin (size a)) (Fin (count a)))
    (w : H → ℕ) :=
  ∀ j ∈ S,
    Realizes π σ (forget (Q j)) (stars F (R.hub j) (group R j)) ∧
    Served δ p₀ β N d (w j) (child a (R.hub j).val) (Q j) (R.hub j) (group R j) π σ

namespace Crown
variable [Nonempty (Main Z ↥T)] (v : Crown a R S π σ Z T A Q cost B)
  (h : Capacity a R T m N d w)

theorem children (q : Children δ p₀ β N d a R S π σ Q w) :
    Offers δ p₀ β (v.entry h) (CertifiedPage δ p₀ β) := by
  intro i z t
  let j : ↥T := i
  let u := R.tag j.val
  have a₀ : Pins.test (targets R T π σ Q) j z := t
  obtain ⟨y,o⟩ := q u (v.table.inside _ j.property)
  have b := o z (π (R.tip j.val)) (σ (R.tip j.val)) a₀
  refine b.step (x:=v.entry h) (i₀:=i) z ?_ (Nat.lt_succ_self _) rfl rfl rfl rfl ?_
  · refine Prod.ext ?_ rfl
    exact (child_at (a:=a) (r:=(heavy a).base.answer) (R.hub u).isLt).symm
  intro o e
  exact Pins.from_shot a₀ (Q:=Q u) e y (fun _ => rfl)

theorem certified (b : 0 ≤ β) (q : Children δ p₀ β N d a R S π σ Q w) :
    CertifiedPage δ p₀ β (v.entry h) :=
  CertifiedPage.install ⟨v.fit h,v.loaded h,b,h.pointer⟩ (v.children h q)

end Crown

end

/-! The mask is computed by a single branch on the actual populated slots. Empty support needs only the scan. -/
section

def crownMask (p : Solver F) (a : Argument F) :=
  if enter a then (p.run a).1 else blank F

def crownTime (δ β : ℝ) (m N d ℓ k : ℕ) :=
  ((N:ℝ)+1) + (Upper.allowance (9/4+δ) N β (d+1) m ℓ +
    Upper.stake (9/4+δ) N k)

def outputTime (δ β : ℝ) (m N d : ℕ) (a : Argument F) (y : Return F) :=
  crownTime δ β m N d ((shortPage a).n true) (Pool.chosen (count a) y.2.2).card

structure Supported (δ : ℝ) (p₀ : Solver F) (β : ℝ) (m N d : ℕ) (a : Argument F)
    (C : Return F → Prop) : Prop where
  pos : 0 ≤ β
  cap : size a ≤ N
  idle : enter a = false → C (blank F)
  live : enter a = true → ∃ x, CertifiedPage δ p₀ β x ∧ x.raw = a ∧
    x.rows = m ∧ x.width = N ∧ x.depth = d+1 ∧ x.prepaid = (shortPage a).n true ∧
    ∀ y, x.claim y → C y

variable {C : Return F → Prop} {p : Solver F} {l : ℕ}

theorem Supported.right (e : Supported δ p₀ β m N d a C) (q : CertifiedPage.Solves δ p₀ p l) :
    C (crownMask p a) := by
  cases h : enter a
  · simpa [crownMask,h] using e.idle h
  obtain ⟨x,g,t,_,_,_,_,b⟩ := e.live h
  rw [crownMask,ite_eq_left h,← t]
  exact b _ (q g).1

end

end

end NR53.Recovery.Book
