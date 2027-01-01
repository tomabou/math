import FastLDMI.Arms.DNS.Classes
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Constant-time agreement test given a class and a witness -/

def Identical (B : Matrix V V K) (u : Finset V) (i j : V) (c : K) :=
  ∀ x ∈ u, B i x = c * B j x

def Marked (B : Matrix V V K) (u : Finset V) (i : V) : Option V → Prop
  | none => ∀ x ∈ u, B i x = 0
  | some x => x ∈ u ∧ B i x ≠ 0

def Witness (B : Matrix V V K) (s u : Finset V) (f : V → Option V) :=
  ∀ i ∈ s, Marked B u i (f i)

def prefer : Option V → Option V → Option V
  | none,y => y
  | some x,_ => some x

theorem Marked.prefer {a b : Option V} (l : Marked B s i a) (r : Marked B t i b) :
    Marked B (s ∪ t) i (prefer a b) := by
  cases a with
  | some x => exact ⟨mem_union_left _ l.1,l.2⟩
  | none =>
    cases b with
    | some x => exact ⟨mem_union_right _ r.1,r.2⟩
    | none => exact fun x h => (mem_union.mp h).elim (l x) (r x)

variable [DecidableEq K] {f : V → Option V} {c : K} {C : Cells V}

/-- `true` certifies agreement. The test can decline to decide. -/
def known (B : Matrix V V K) (C : Cells V) (f : V → Option V) (i j : V) (c : K) :
    Measured Bool :=
  if c = 0 then
    ⟨(f i).isNone,steps [.read,.jump,.read,.read,.jump,.write]⟩
  else if C.name i = C.name j then
    match f j with
    | none => ⟨true,steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,.write]⟩
    | some x => ⟨decide (B i x = c * B j x),
        steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,
          .read,.read,.read,.read,.read,.read,.mul,.add,.jump,.write]⟩
  else ⟨false,steps [.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

theorem known_cost (B : Matrix V V K) (C : Cells V) (f : V → Option V)
    (i j : V) (c : K) : (known B C f i j c).time ≤ 22 := by
  unfold known
  split
  · simp [steps]
  split
  · cases f j <;> simp [steps]
  simp [steps]

theorem known_true (p : C.Valid B s u) (w : Witness B s u f)
    (a : i ∈ s) (b : j ∈ s) (t : (known B C f i j c).result = true) :
    Identical B u i j c := by
  unfold known at t
  split at t
  next hc =>
    have z := w i a
    cases e : f i with
    | some x => simp [e] at t
    | none => rw [e] at z; exact fun x h => by rw [hc,zero_mul]; exact z x h
  split at t
  next k =>
    obtain ⟨d,_,r⟩ := p.link i a j b k
    have z := w j b
    cases e : f j with
    | none =>
      rw [e] at z
      exact fun x h => by rw [r x h,z x h,mul_zero,mul_zero]
    | some x =>
      rw [e] at z t
      simp only [decide_eq_true_eq,r x z.1] at t
      rw [← mul_right_cancel₀ z.2 t]
      exact r
  contradiction

theorem known_false (w : Witness B s u f) (a : i ∈ s) (b : j ∈ s)
    (t : (known B C f i j c).result ≠ true) (e : Identical B u i j c) :
    C.name i ≠ C.name j ∧ Scale B u i j := by
  have z : c ≠ 0 := by
    intro q
    have l := w i a
    apply t
    rw [known,if_pos q]
    cases h : f i with
    | none => rfl
    | some x =>
      rw [h] at l
      exact (l.2 (by rw [e x l.1,q,zero_mul])).elim
  refine ⟨?_,c,z,e⟩
  intro r
  apply t
  rw [known,if_neg z,if_pos r]
  have l := w j b
  cases h : f j with
  | none => rfl
  | some x => rw [h] at l; simp [e x l.1]

end FastLDMI.Arms.DNS
