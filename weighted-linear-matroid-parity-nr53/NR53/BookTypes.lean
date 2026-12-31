import NR53.BookConnect
import NR53.GroupTwo

/-! Collect all sound physical pages in one input family. This gives a uniform program before the directory, the query, or the number of components is specified. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}

section
variable {w : Directory F J} {i : J}

theorem Directory.program (e : 0 < δ) (h : w.Legal) (n : ∀ i, Node w i) :
    ∃ (p : Code F (Argument F) (Return F)) (C : ℕ), ∀ i, ∃! y : Return F × ℕ,
      Returns p (w.raw i) y.1 y.2 ∧ w.claim i y.1 ∧
      (y.2:ℝ) ≤ C * target δ (w.zone i).m (w.zone i).N := by
  let d := fun i => (n i).descent e h
  exact Stem.program d e (h.bounded e d) empty (fun _ => rfl)

universe u
structure Family (F : Type) [Field F] [DecidableEq F] where
  J : Type u
  w : Directory F J
  legal : w.Legal
  node : ∀ i, Node w i

abbrev All (F : Type) [Field F] [DecidableEq F] := Σ z : Family.{u} F, z.J

def joint (F : Type) [Field F] [DecidableEq F] : Directory F (All.{u} F) where
  raw j := j.1.w.raw j.2
  zone j := j.1.w.zone j.2
  ref j := j.1.w.ref j.2
  claim j := j.1.w.claim j.2

theorem legal (F : Type) [Field F] [DecidableEq F] : (joint.{u} F).Legal :=
  ⟨fun j => j.1.legal.works j.2,fun j => j.1.legal.panel j.2,
    fun j => j.1.legal.size j.2,fun j => j.1.legal.area j.2,
    fun j => j.1.legal.share j.2,fun j => j.1.legal.mass j.2,
    fun j => j.1.legal.labels j.2,fun j => j.1.legal.active j.2⟩

def together (a : All.{u} F) : Node (joint F) a where
  V := (a.1.node a.2).V
  c := (a.1.node a.2).c
  tip := (a.1.node a.2).tip
  job := (a.1.node a.2).job
  links := by
    intro k z t
    have l := (a.1.node a.2).links k z t
    dsimp only [joint,Directory.arg] at *
    split at l
    · exact l
    obtain ⟨j,b,c,d⟩ := l
    exact ⟨⟨a.1,j⟩,b,c,d⟩

theorem program (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ (p : Code F (Argument F) (Return F)) (C : ℕ),
      ∀ (J : Type u) (w : Directory F J), w.Legal → (∀ i, Node w i) →
        ∀ i, ∃! y : Return F × ℕ, Returns p (w.raw i) y.1 y.2 ∧ w.claim i y.1 ∧
          (y.2:ℝ) ≤ C * target δ (w.zone i).m (w.zone i).N := by
  obtain ⟨p,C,b⟩ := Directory.program e (legal.{u} F) together
  exact ⟨p,C,fun J w h n i => b ⟨⟨J,w,h,n⟩,i⟩⟩

end

/-! The selected masks and the position of the terminal do not change the original price classes. -/
section
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins

section
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {i : Fin (size a)} {b : Bool}

omit [Field F] [DecidableEq F] in
theorem below (a : Argument F) (e : size a ≤ (sheet a).1)
    (i : Fin (size a)) : i.val < (sheet a).1 := i.isLt.trans_le e

omit [Field F] [DecidableEq F] in
theorem position (e : size a ≤ (sheet a).1) (i : Fin (size a)) :
    (refresh a r b).row i.val = (sheet a).row i.val := by
  rw [row (below _ e i),ite_eq_right (by have := i.isLt; omega : i.val ≠ size a + 1)]

omit [DecidableEq F] in
theorem typed (h : Typed (sheet a) R S π σ) :
    Typed (refresh a r b) R S π σ := by
  have m := below a h.size
  refine ⟨h.size,?_,?_,?_,?_,?_,?_⟩
  · intro k t
    rw [flex t]
    exact h.gate k t
  · intro i; rw [flex (m i)]; exact h.openAt _
  · intro i a; rw [owner (m i)]; exact h.owns _ a
  · intro i a; rw [grade (m i)]; exact h.price _ a
  · intro i a; rw [position h.size]; exact h.bit _ a
  · intro i a;rw [bypass (m i)];rw [flex (m i)] at a; exact h.skip _ a

theorem test_orientation {pin : Fin (size a)} {w g : ℤ}
    (h : Typed (sheet a) R S π σ)
    (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size a) a.2))
    (t : a.2 i.val ≠ 0) : (sheet a).row i.val = !(testRow a) := by
  have same (j : Fin (size a)) (u : a.2 j.val ≠ 0) :
      (sheet a).row j.val = (sheet a).row i.val := by
    obtain ⟨c,_,_,v⟩ := q.supported i t
    obtain ⟨d,_,_,r⟩ := q.supported j u
    exact (h.sides d c).mpr (v.trans r.symm)
  have d : unilateral a (!(sheet a).row i.val) :=
    ⟨⟨_,i.isLt,t⟩,fun j m u => by rw [Bool.not_not]; exact same ⟨j,m⟩ u⟩
  rw [d.row,Bool.not_not]

end

/-! A physical table reserves address zero on each side for an incoming probe. All other entries and the source remain fixed. -/
section
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}

section

abbrev Axis (a : Argument F) := Bool ⊕ Fin (size a)

def source (a : Argument F) : Axis a := .inl false
def probe (a : Argument F) : Axis a := .inl true
def direction (a : Argument F) (i : Axis a) := (sheet a).row (idAt i)
def slot (a : Argument F) (i : Axis a) := (sheet a).num (idAt i)
def bit (a : Argument F) (i : Axis a) := if i = probe a then testRow a else direction a i
def mtx (a : Argument F) (D : Skew.Family F (Fin (size a)) U) (z : Fin (size a) → F) :=
  Force.build D.B D.c z

variable {i j : Axis a}

structure Fields (a : Argument F) {D : Skew.Family F (Fin (size a)) U} (R : Hubs D H) (S : Set H) : Prop where
  internal : root a = false
  dim : (sheet a).1 = size a + 2
  r : 0 < (input a).c
  c : 0 < (input a).d
  pin : slot a (probe a) = 0
  pos : ∀ i ∈ zone R S, i ≠ probe a → 0 < slot a i
  left : ∀ i ∈ zone R S, i ≠ probe a → direction a i = true →
    slot a i < (input a).c + (input a).a ∧ rowAt a (slot a i) = idAt i
  right : ∀ i ∈ zone R S, i ≠ probe a → direction a i = false →
    slot a i < (input a).d + (input a).b ∧ colAt a (slot a i) = idAt i
  zero : ∀ i ∈ zone R S, ∀ j ∈ zone R S, i ≠ probe a → j ≠ probe a →
    direction a i = direction a j → mtx a D 0 i j = 0
  grid : ∀ i ∈ zone R S, ∀ j ∈ zone R S, i ≠ probe a → j ≠ probe a →
    direction a i = true → direction a j = false →
    (input a).data (slot a i) (slot a j) = mtx a D 0 i j

omit [DecidableEq F]

theorem keep (x : i ≠ probe a) (y : j ≠ probe a) :
    mtx a D (atN (size a) a.2) i j = mtx a D 0 i j := by
  rcases i with (_|_)|i <;> rcases j with (_|_)|j <;> first | rfl | exact (x rfl).elim | exact (y rfl).elim

theorem incoming (y : j ≠ probe a) :
    mtx a D (atN (size a) a.2) (probe a) j = read a (idAt j) := by
  rcases j with (_|_)|j
  · exact (ite_eq_right (Nat.lt_irrefl (size a))).symm
  · exact (y rfl).elim
  · exact (ite_eq_left j.isLt).symm

theorem outgoing (x : i ≠ probe a) :
    mtx a D (atN (size a) a.2) i (probe a) = -read a (idAt i) := by
  rcases i with (_|_)|i
  · exact congrArg Neg.neg (ite_eq_right (Nat.lt_irrefl (size a))).symm
  · exact (x rfl).elim
  · exact congrArg Neg.neg (ite_eq_left i.isLt).symm

end

/-! Inserting either orientation of a unilateral query gives the signed terminal entries and leaves every old cell unchanged. -/
section
variable {i j : Axis a}

section

theorem bit_of (e : (sheet a).1 = size a + 2) (i : Axis a) :
    (refresh a r (testRow a)).row (idAt i) = bit a i := by
  have h : idAt i < (sheet a).1 := by
    rw [e]
    rcases i with (_|_)|i <;> simp [idAt]; omega
  rw [row h,bit]
  rcases i with (_|_)|i <;> simp [idAt,probe,direction]
  have := i.isLt
  exact ite_eq_right (by omega : i.val ≠ size a+1)

omit [Field F] [DecidableEq F] in
theorem slot_of (e : (sheet a).1 = size a + 2) (i : Axis a) :
    (refresh a r b).num (idAt i) = slot a i := by
  apply num
  rw [e]
  rcases i with (_|_)|i <;> simp [idAt]; omega

theorem quiet {pin : Fin (size a)} {w g : ℤ}
    (h : Typed (sheet a) R S π σ)
    (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size a) a.2))
    (i : Axis a) (e : i ≠ probe a) (z : testRow a = bit a i) :
    read a (idAt i) = 0 := by
  rcases i with (_|_)|i
  · exact ite_eq_right (Nat.lt_irrefl (size a))
  · exact (e rfl).elim
  · rw [read,idAt,ite_eq_left i.isLt]
    by_contra n
    have x := test_orientation h q n
    rw [bit,ite_eq_right e] at z
    change testRow a = (sheet a).row i.val at z
    rw [← z] at x
    cases t : testRow a <;> rw [t] at x <;> contradiction

namespace Fields
variable (h : Fields a R S)
include h

theorem cell (u : i ∈ zone R S) (v : j ∈ zone R S)
    (x : bit a i = true) (y : bit a j = false) :
    (heavy a).data (slot a i) (slot a j) = mtx a D (atN (size a) a.2) i j := by
  rw [bit] at x y
  by_cases e : i = probe a
  · subst i
    have l : j ≠ probe a := by intro d; rw [d,x] at y; contradiction
    rw [ite_eq_right l] at y
    obtain ⟨m,n⟩ := h.right j v l y
    rw [h.pin,inserted_row h.internal (by simpa using x) m,n,incoming l]
  rw [ite_eq_right e] at x
  obtain ⟨m,n⟩ := h.left i u e x
  by_cases l : j = probe a
  · subst j
    rw [h.pin,inserted_col h.internal (by simpa using y) m,n,outgoing e]
  rw [ite_eq_right l] at y
  rw [same h.internal _ _ m (h.pos _ u e) (h.pos _ v l),keep e l]
  exact h.grid _ u _ v e l x y

end Fields

end

/-! The refreshed addresses agree with the alternating form, including on same-side cells of unused directions. -/
namespace Fields
variable (h : Fields a R S)
  {pin : Fin (size a)} {w g : ℤ}
  (t : Typed (sheet a) R S π σ)
  (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size a) a.2))

include h t q

theorem vanish (u : i ∈ zone R S) (v : j ∈ zone R S) (e : bit a i = bit a j) :
    mtx a D (atN (size a) a.2) i j = 0 := by
  by_cases l : i = probe a
  · subst i
    by_cases d : j = probe a
    · subst j; rfl
    have r : testRow a = bit a j := (show bit a (probe a) = testRow a by simp [bit]).symm.trans e
    rw [incoming d,quiet t q j d r]
  by_cases d : j = probe a
  · subst j
    have r : testRow a = bit a i := (show bit a (probe a) = testRow a by simp [bit]).symm.trans e.symm
    rw [outgoing l,quiet t q i l r,neg_zero]
  rw [keep l d]
  exact h.zero _ u _ v l d (by simpa [bit,l,d] using e)

theorem fit : RegionFit (refresh a r (testRow a)) R S
    (mtx a D (atN (size a) a.2)) (heavy a).data := by
  constructor
  · intro i x j y
    rw [bit_of h.dim,bit_of h.dim]
    exact h.vanish t q x y
  · intro i x j y
    rw [bit_of h.dim,bit_of h.dim,slot_of h.dim,slot_of h.dim]
    exact h.cell x y

end Fields

end

end

end

end Book

end NR53.Recovery
