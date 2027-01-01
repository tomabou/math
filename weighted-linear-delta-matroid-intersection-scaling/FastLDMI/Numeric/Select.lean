import FastLDMI.Numeric.Counts

/-!
# The four price-movement rules

The larger color class is measured by cardinality except in the dense
case, where it is measured by excess terminal count. Rule 3 accepts a
size filter for the upper band. Taking all sizes zero gives the unrestricted
version of the rule.
-/

namespace FastLDMI.Numeric

open Finset

inductive Rule where
  | single
  | dense
  | individual
  | sparse
  deriving DecidableEq, Repr

namespace Tree

variable {T V : Type} [DecidableEq V] (B : Tree T V) (U : Finset T)

def equal := B.small.filter fun v => B.number U v = B.degree v

def rich := B.small.filter fun v => B.degree v < B.number U v

def excess (v : V) := B.number U v - B.degree v

def rule : Rule :=
  if B.verts.card = 1 then .single
  else if 4 * B.verts.card ≤ U.card then .dense
  else if B.verts.card ≤ 4 * (B.equal U).card then .individual
  else .sparse

def candidates (h : Nat) (size : V → Nat) : Rule → Finset V
  | .single => B.verts
  | .dense => B.verts.filter fun v => B.degree v < B.number U v
  | .individual => (B.equal U).filter fun v => size v ≤ h
  | .sparse => B.rich U

def score (r : Rule) (v : V) := if r = .dense then B.excess U v else 1

def sideScore (P : Finset V) (w : V → Nat) (color : Bool) :=
  ∑ v ∈ P.filter (fun v => B.shade v = color), w v

def majority (P : Finset V) (w : V → Nat) :=
  decide (B.sideScore P w false ≤ B.sideScore P w true)

def choose (P : Finset V) (w : V → Nat) :=
  P.filter fun v => B.shade v = B.majority P w

def selected (h : Nat) (size : V → Nat) : Rule × Finset V :=
  let r := B.rule U
  (r, B.choose (B.candidates U h size r) (B.score U r))

def Independent (P : Finset V) :=
  ∀ e ∈ B.edges, B.src e ∈ P → B.dst e ∉ P

/-- An optional restriction for large problems. Summed sizes count each
physical axis at most twice. -/
def Light (h : Nat) (size : V → Nat) :=
  (∀ v ∈ B.equal U, size v ≤ h) ∨
    (128*h < U.card ∧ ∑ v ∈ B.equal U, size v ≤ 2*h^2)

variable {B U} {P : Finset V} {w : V → Nat} {h : Nat} {size : V → Nat}

omit [DecidableEq V] in
theorem choose_sub : B.choose P w ⊆ P := filter_subset .. 

omit [DecidableEq V] in
theorem Shape.choose_independent (s : B.Shape) : B.Independent (B.choose P w) := by
  intro e he a b
  exact s.colored e he (((mem_filter.mp a).2).trans ((mem_filter.mp b).2.symm))

omit [DecidableEq V] in
theorem choose_half (B : Tree T V) (P : Finset V) (w : V → Nat) :
    (∑ v ∈ P, w v) ≤ 2 * ∑ v ∈ B.choose P w, w v := by
  have e : B.sideScore P w true + B.sideScore P w false = ∑ v ∈ P, w v := by
    have eq : P.filter (fun v => ¬ B.shade v = true) = P.filter (fun v => B.shade v = false) :=
      by ext v; simp
    have := P.sum_filter_add_sum_filter_not (fun v => B.shade v = true) w
    rw [eq] at this
    exact this
  change _ ≤ 2 * B.sideScore P w (B.majority P w)
  unfold majority
  by_cases k : B.sideScore P w false ≤ B.sideScore P w true
  · rw [decide_eq_true k]
    omega
  · rw [decide_eq_false k]
    omega

omit [DecidableEq V] in
theorem choose_card (B : Tree T V) (P : Finset V) :
    P.card ≤ 2 * (B.choose P (fun _ => 1)).card := by
  simpa using B.choose_half P (fun _ => 1)

theorem Light.many (hsize : B.Light U h size) (below : U.card < 4 * B.verts.card)
    (room : B.verts.card ≤ 4 * (B.equal U).card) :
    B.verts.card ≤ 8 * (B.candidates U h size .individual).card := by
  have count := card_filter_add_card_filter_not (s:=B.equal U) (fun v => size v ≤ h)
  simp only [candidates]
  rcases hsize with all | ⟨high,tot⟩
  · have e : (B.equal U).filter (fun v => size v ≤ h) = B.equal U := filter_true_of_mem all
    rw [e]; omega
  let bad := (B.equal U).filter fun v => ¬ size v ≤ h
  have lo : bad.card * (h+1) ≤ ∑ v ∈ bad, size v := by
    have a := sum_le_sum (s:=bad) (f:=fun _ => h+1) (g:=size) (fun v hv =>
      Nat.lt_of_not_ge (mem_filter.mp hv).2)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using a
  have hi : ∑ v ∈ bad, size v ≤ ∑ v ∈ B.equal U, size v :=
    sum_le_sum_of_subset (filter_subset ..)
  have maxBad : bad.card ≤ 2*h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < h+1 by omega)
    rw [Nat.pow_two] at tot
    rw [Nat.mul_add (2*h),Nat.mul_one,Nat.mul_assoc]
    omega
  unfold bad at maxBad
  omega

namespace Ready

variable (r : B.Ready U)
include r

theorem split_small : B.small.card = (B.equal U).card + (B.rich U).card := by
  have eq : B.small.filter (fun v => ¬ B.number U v = B.degree v) = B.rich U := by
    ext v
    simp only [rich,mem_filter]
    by_cases h : v ∈ B.small
    · obtain ⟨a,b⟩ := mem_filter.mp h
      have := r.enough a b
      simp only [h, true_and]
      omega
    · simp [h]
  have k := card_filter_add_card_filter_not (s:=B.small) (fun v => B.number U v = B.degree v)
  rw [eq] at k
  exact k.symm

theorem dense_mass (large : 4 * B.verts.card ≤ U.card) :
    U.card ≤ 2 * ∑ v ∈ B.verts.filter (fun v => B.degree v < B.number U v), B.excess U v := by
  have h : ∀ v ∈ B.verts, B.number U v ≤ B.degree v +
      if B.degree v < B.number U v then B.excess U v else 0 := by
    intro v _
    unfold excess
    split <;> omega
  have a := sum_le_sum h
  rw [r.shape.sum_number, sum_add_distrib, r.shape.sum_degree] at a
  rw [sum_filter]
  have := r.shape.size
  omega

theorem sparse_mass (many : B.verts.card ≠ 1) (below : U.card < 4 * B.verts.card)
    (few : 4 * (B.equal U).card < B.verts.card) :
    U.card ≤ 16 * ∑ v ∈ B.choose (B.rich U) (fun _ => 1), B.excess U v := by
  have a := r.many_small many
  have b := r.split_small
  have c := B.choose_card (B.rich U)
  have p : ∀ v ∈ B.choose (B.rich U) (fun _ => 1), 2 ≤ B.excess U v := by
    intro v hv
    have e : v ∈ B.rich U := choose_sub hv
    have x := (mem_filter.mp e).2
    have y : v ∈ B.small := (mem_filter.mp e).1
    have z := r.parity v (mem_filter.mp y).1
    unfold excess
    omega
  have q := sum_le_sum p
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at q
  omega

end Ready

/-- Facts sufficient for a legal movement and its potential estimate. -/
structure Selection (B : Tree T V) (U : Finset T) (h : Nat) (size : V → Nat)
    (r : Rule) (P : Finset V) : Prop where
  subset : P ⊆ B.verts
  independent : B.Independent P
  good : ∀ v ∈ P, B.degree v ≤ B.number U v
  individual : r = .individual →
    B.verts.card ≤ 16 * P.card ∧
      ∀ v ∈ P, B.degree v ≤ 2 ∧ B.number U v = B.degree v ∧ size v ≤ h
  common : r ≠ .individual → U.card ≤ 16 * ∑ v ∈ P, B.excess U v

theorem Selection.nonempty {r : Rule} (sel : B.Selection U h size r P) (ok : B.Ready U) :
    P.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  subst P
  by_cases q : r = .individual
  · have := (sel.individual q).1
    have := ok.shape.size
    simp only [card_empty] at *
    omega
  · have := sel.common q
    have := ok.live
    simp only [sum_empty] at *
    omega

theorem Ready.select (r : B.Ready U) (light : B.Light U h size) :
    B.Selection U h size (B.selected U h size).1 (B.selected U h size).2 := by
  unfold selected rule
  split
  next one =>
    let c := B.choose B.verts (fun _ => 1)
    have eq : c = B.verts :=
      eq_of_subset_of_card_le choose_sub (by
        have h := B.choose_card B.verts; unfold c; omega)
    change B.Selection U h size .single c
    refine ⟨choose_sub,r.shape.choose_independent,fun v _ => ?_,by simp,fun _ => ?_⟩
    · rw [r.shape.degree_single (v:=v) one]; exact Nat.zero_le _
    · rw [eq]
      have e : ∑ v ∈ B.verts, B.excess U v = U.card := by
        simp [excess,r.shape.degree_single one,r.shape.sum_number]
      rw [e]; omega
  next many =>
    split
    next large =>
      let D := B.verts.filter fun v => B.degree v < B.number U v
      change B.Selection U h size .dense (B.choose D (B.excess U))
      refine ⟨choose_sub.trans (filter_subset ..),r.shape.choose_independent,
        fun _ hv => Nat.le_of_lt (mem_filter.mp (choose_sub hv)).2,
        by simp,fun _ => ?_⟩
      have e := r.dense_mass large
      change U.card ≤ 2 * ∑ v ∈ D, B.excess U v at e
      have f := B.choose_half D (B.excess U)
      omega
    next below =>
      have low := Nat.lt_of_not_ge below
      split
      next room =>
        let D := B.candidates U h size .individual
        change B.Selection U h size .individual (B.choose D (fun _ => 1))
        have get (v : V) (hv : v ∈ B.choose D (fun _ => 1)) :
            ((v ∈ B.verts ∧ B.degree v ≤ 2) ∧ B.number U v = B.degree v) ∧ size v ≤ h := by
          have e : v ∈ D := choose_sub hv
          simpa only [D,candidates,equal,small,mem_filter] using e
        refine ⟨fun _ h => (get _ h).1.1.1,r.shape.choose_independent,
          fun _ h => (get _ h).1.2.ge,fun _ => ⟨?_,fun v hv =>
            ⟨(get v hv).1.1.2,(get v hv).1.2,(get v hv).2⟩⟩,by simp⟩
        have e : B.verts.card ≤ 8 * D.card := light.many low room
        have f := B.choose_card D
        omega
      next few =>
        change B.Selection U h size .sparse (B.choose (B.rich U) (fun _ => 1))
        refine ⟨choose_sub.trans ((filter_subset ..).trans (filter_subset ..)),
          r.shape.choose_independent,fun _ hv => Nat.le_of_lt (mem_filter.mp (choose_sub hv)).2,
          by simp,fun _ => r.sparse_mass many low (Nat.lt_of_not_ge few)⟩

end Tree
end FastLDMI.Numeric
