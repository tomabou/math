import NR53.Prefix
import NR53.Augment

/-!
Real (stored) flips in the tail, including partial observations after
look-ahead. Stored memberships are allowed to differ from the comparison
witness in a snapshot. They have to agree only on the observed axes.
Numerical movements may be interleaved without changing stored bits.
-/
set_option autoImplicit false
namespace NR15.Flag.Tail

open Finset NR53 NR53.Snapshot
variable {p : ℕ}

def changed (X Y : Selection p) := (X \ Y) ∪ (Y \ X)
def candidates (X Y Z : Selection p) := changed X Y ∩ changed Y Z

theorem changed_card (X Y : Selection p) : #(changed X Y) = distance X Y := by
  unfold changed distance
  rw [card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1

/-- Candidate flips increase mismatch, all other flips decrease it. -/
theorem toggle (X Y Z : Selection p) :
    distance X Y + distance Y Z = distance X Z + 2*#(candidates X Y Z) := by
  have a : changed X Z = (changed X Y ∪ changed Y Z) \ candidates X Y Z := by
    ext; simp [changed,candidates]; tauto
  have b : candidates X Y Z ⊆ changed X Y ∪ changed Y Z :=
    Subset.trans inter_subset_left subset_union_left
  have c := card_sdiff_add_card_eq_card b
  have d := card_union_add_card_inter (changed X Y) (changed Y Z)
  rw [← changed_card,← changed_card,← changed_card,a]
  unfold candidates at *
  omega

theorem align_distance (Y Z E : Selection p) :
    distance Y (align Y Z E) + distance Z (align Y Z E) = distance Y Z := by
  have a : changed Y (align Y Z E) = changed Y Z \ E := by
    ext; simp [changed,align]; tauto
  have b : changed Z (align Y Z E) = changed Y Z ∩ E := by
    ext; simp [changed,align]; tauto
  rw [← changed_card,← changed_card,← changed_card,a,b]
  exact card_sdiff_add_card_inter _ _

theorem full_candidates (X Y Z : Selection p) :
    #(candidates X Y Z) = distance Z (align Y Z (changed X Y)) := by
  rw [← changed_card]
  apply congrArg Finset.card
  ext
  simp [candidates,changed,align]
  tauto

theorem visible (Y K Z E : Selection p) (h : Y ∩ E = K ∩ E) :
    align Y Z E = align K Z E := by rw [align,align,h]

def seen (Z Y E : Selection p) := distance Z (align Y Z E)

theorem flips (X Y Z E : Selection p) :
    distance X Y + distance Y (align Y Z E) + seen Z Y E =
      distance X Z + 2*#(candidates X Y Z) := by
  rw [add_assoc,seen,align_distance,toggle]

theorem distance_le (X Y : Selection p) : distance X Y ≤ X.card + Y.card :=
  Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)

/-- The look-ahead rule is tested on counts of candidates, not on the
number of actual changes. -/
def Guard (f : ℕ) (X Y Z E : Selection p) :=
  #(candidates X Y Z) ≤ f * max 1 (seen Z Y E)

theorem Guard.full {f : ℕ} (h : 0 < f) (X Y Z : Selection p) :
    Guard f X Y Z (changed X Y) :=
  (full_candidates X Y Z).le.trans
    ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ h))

variable {F : Type} [Field F] {r e : ℕ} {A : Mat F r p} {c : Fin p → ℤ}
  {U V W : Snapshot r p e} {b d : Counts} {X Y : Selection p} {f q a l k : ℕ}

/-- The three counts respectively track preparations and consumptions,
full releases at ends of chunks, and stored membership flips. -/
inductive History (A : Mat F r p) (c : Fin p → ℤ) (f q : ℕ)
    (U : Snapshot r p e) (X : Selection p) :
    Snapshot r p e → Selection p → Counts → ℕ → ℕ → ℕ → Prop where
  | start (ok : U.valid A c) : History A c f q U X U X Counts.zero 0 0 0
  | silent {V W B Z a l k d}
      (pre : History A c f q U X V Z B a l k)
      (step : Action A c V W d) (same : V.marks = W.marks) :
      History A c f q U X W Z (B.append d) a l k
  | watch {V B Z a l k}
      (pre : History A c f q U X V Z B a l k) (Y E : Selection p)
      (agree : Y ∩ E = V.chosen ∩ E) (guard : Guard f Z Y V.marks E) :
      History A c f q U X {V with marks := align V.chosen V.marks E} Y
        (B.append ⟨0,0,(align V.chosen V.marks E \ V.marks).card,
          (V.marks \ align V.chosen V.marks E).card,0⟩) (a+1) l (k+distance Z Y)
  | release {V B Z a l k}
      (pre : History A c f q U X V Z B a l k) (Y : Selection p)
      (old : Z.card ≤ q) (new : Y.card ≤ q) :
      History A c f q U X V Y B a (l+1) (k+distance Z Y)

theorem History.prefix (h : History A c f q U X V Y b a l k) : Prefix A c U V b := by
  induction h with
  | start ok => exact .start ok
  | silent _ step _ ih => exact .more ih step
  | watch _ _ E _ _ ih => exact .more ih (.watch E)
  | release _ _ _ _ ih => exact ih

theorem History.balance (h : History A c f q U X V Y b a l k) :
    k + distance Y V.marks ≤ distance X U.marks + 2*f*(a + b.added + b.removed) + 4*q*l := by
  induction h with
  | start ok => simp [Counts.zero]
  | @silent V W B Z a l k d pre step same ih =>
    have m := Nat.mul_le_mul_left (2*f) (show a+B.added+B.removed ≤
      a+(B.append d).added+(B.append d).removed by simp [Counts.append]; omega)
    rw [← same]
    omega
  | @watch V B Z a l k pre Y E agree guard ih =>
    have eq := flips Z Y V.marks E
    unfold Guard at guard
    have j := guard.trans (Nat.mul_le_mul_left f
      (show max 1 (seen V.marks Y E) ≤ 1 + seen V.marks Y E by omega))
    rw [mul_add,mul_one] at j
    have u := visible Y V.chosen V.marks E agree
    have y : seen V.marks Y E =
        (V.marks \ align V.chosen V.marks E).card +
        (align V.chosen V.marks E \ V.marks).card := by rw [seen,u,distance]
    rw [u] at eq
    simp only [Counts.append]
    have e : 2*f*(a+1+(B.added+(align V.chosen V.marks E \ V.marks).card)+
        (B.removed+(V.marks \ align V.chosen V.marks E).card)) =
        2*f*(a+B.added+B.removed) + 2*f + 2*(f*seen V.marks Y E) := by rw [y]; ring
    rw [e]
    omega
  | @release V B Z a l k pre Y old new ih =>
    have m := distance_le Z Y
    have t := distance_triangle Y Z V.marks
    have e : distance Y Z = distance Z Y := add_comm _ _
    rw [e] at t
    rw [Nat.mul_succ]
    omega

/-- T2 on any digit prefix. This version keeps the numerical marks between
chunks. It neither resets them nor forces an observation at a release. -/
theorem History.t2 (h : History A c f q U X V Y b a l k)
    {K : Selection p} (full : Completed A K ∅) (start : 4*cost c K ≤ U.amount c + 12*r)
    (empty : U.marks = ∅) (small : U.vertices ≤ 2*r) (physical : X = U.chosen) :
    k ≤ r + 2*f*(a + 15000*r*logFactor r) + 4*q*l := by
  have t := (h.prefix.w6 full start empty small).1
  have s := h.prefix.origin.basis.2
  have z := distance_le X U.marks
  rw [physical,empty,card_empty] at z
  have bnd := Nat.mul_le_mul_left (2*f)
    (show a+b.added+b.removed ≤ a+15000*r*logFactor r by omega)
  have g := h.balance
  rw [physical,empty] at g
  omega

end NR15.Flag.Tail
