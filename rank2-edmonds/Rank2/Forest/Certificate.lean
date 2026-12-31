import Rank2.Forest.Symbolic
import Rank2.Internal.Basic

/-!
# The rank certificate (18)

We do not charge an excluded tree. The actual projection used for the first
table is `1 - (inactive + blocked + ∑ output)`, independently of which trees
will pass the remaining tests. The internal condition is a scalar transfer.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Matrix Transfer Pencil Internal

structure Candidate (m : ℕ) (K : Type) where
  supp : Support m
  a : Left m K
  b : Right m K
  e : Right m K
  r : Left m K

variable {I J H K : Type} [Field K] [Fintype H] {m : ℕ}

namespace Candidate

def output (c : Candidate m K) := c.e * c.a
def input (c : Candidate m K) := c.b * c.r

theorem output_rank (c : Candidate m K) : c.output.rank ≤ 1 :=
  (rank_mul_le_left c.e c.a).trans ((rank_le_card_width _).trans (by simp))

def outside (c : Candidate m K) (C Q : Mid m K) :=
  (mask c.supp K - c.input)*C*Q = (mask c.supp K - c.input)*C*mask c.supp K*Q

structure Pass (c : Candidate m K) (C : Mid m K) (R : Matrix (Line m) J K)
    (Q : Mid m K) (t : Fin m → K) : Prop where
  supportA : c.a * mask c.supp K = c.a
  supportR : c.r * mask c.supp K = c.r
  input : mask c.supp K * R = c.input * R
  outer : c.outside C Q
  inner : Vanishes c.a C c.b c.supp t

variable {C Q : Mid m K} {R : Matrix (Line m) J K} {t : Fin m → K}
    {c : Candidate m K}

theorem Pass.cancel (h : c.Pass C R Q t) :
    c.output.map (liftHom m K) * res (C.map (liftHom m K)) (displacement c.supp t) *
      c.input.map (liftHom m K) = 0 := by
  have hv := h.inner
  unfold Vanishes at hv
  rw [output,Candidate.input,Matrix.map_mul,Matrix.map_mul,
      Matrix.mul_assoc (c.e.map _), ← Matrix.mul_assoc _ (c.b.map _),
      Matrix.mul_assoc (c.e.map _),hv,Matrix.mul_zero,Matrix.zero_mul]

end Candidate

def projection (c : H → Candidate m K) (passive blocked : Support m) :=
  (1 : Mid m K) - (mask passive K + mask blocked K + ∑ i, (c i).output)

structure Certificate (C : Mid m K) (L : Matrix I (Line m) K)
    (R : Matrix (Line m) J K) (s : Support m) (t : Fin m → K)
    (c : H → Candidate m K) (good : H → Prop) (passive blocked : Support m) : Prop where
  contained : ∀ i, Inside (c i).supp s
  apart : ∀ i j, i ≠ j → Apart (c i).supp (c j).supp
  inactive : Inside passive s
  disjoint : ∀ i, Apart passive (c i).supp
  first : L * projection c passive blocked = 0
  zeroRight : mask passive K * R = 0
  zeroQ : mask passive K * projection c passive blocked = 0
  second : mask passive K * C * projection c passive blocked = 0
  pass : ∀ i, good i → (c i).Pass C R (projection c passive blocked) t

namespace Certificate
variable {C : Mid m K} {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}
    {s passive blocked : Support m} {t : Fin m → K} {c : H → Candidate m K}
    {good : H → Prop}

def tile (c : H → Candidate m K) (passive : Support m) (good : H → Prop) :
    Option (Subtype good) → Support m
  | none => passive
  | some i => (c i.val).supp

def tileOut (c : H → Candidate m K) (passive : Support m) (good : H → Prop) :
    Option (Subtype good) → Mid m K
  | none => mask passive K
  | some i => (c i.val).output

def tileIn (c : H → Candidate m K) (good : H → Prop) : Option (Subtype good) → Mid m K
  | none => 0
  | some i => (c i.val).input

theorem checks (h : Certificate C L R s t c good passive blocked) :
    Checks C R (projection c passive blocked)
      (fun i => mask (tile c passive good i) K)
      (tileOut c passive good) (tileIn c good) := by
  constructor
  · intro i
    exact mask_idem _
  · intro i j hij
    apply mask_orth
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact h.disjoint _
    | some i =>
      cases j with
      | none => exact (h.disjoint _).symm
      | some j =>
        exact h.apart i j (fun e => hij (congrArg some (Subtype.ext e)))
  · rintro (_ | i)
    · exact mask_idem _
    · rw [tileOut,tile,Candidate.output,Matrix.mul_assoc,(h.pass _ i.property).supportA]
  · rintro (_ | i)
    · exact Matrix.zero_mul _
    · rw [tileIn,tile,Candidate.input,Matrix.mul_assoc,(h.pass _ i.property).supportR]
  · rintro (_ | i)
    · rw [tile,tileIn,Matrix.zero_mul,h.zeroRight]
    · exact (h.pass _ i.property).input
  · rintro (_ | i)
    · rw [tile,tileIn,sub_zero,h.second, Matrix.mul_assoc _ (mask _ _),h.zeroQ,
        Matrix.mul_zero]
    · exact (h.pass _ i.property).outer

theorem vanished (h : Certificate C L R s t c good passive blocked)
    (i : Option (Subtype good)) :
    (tileOut c passive good i).map (liftHom m K) *
      res (C.map (liftHom m K)) (displacement (tile c passive good i) t) *
      (tileIn c good i).map (liftHom m K) = 0 := by
  cases i with
  | none => rw [tileIn,Matrix.map_zero _ (map_zero _),Matrix.mul_zero]
  | some i => exact (h.pass _ i.property).cancel

theorem rank_sum_outputs (c : H → Candidate m K) :
    (∑ i, (c i).output).rank ≤ Fintype.card H := by
  classical
  suffices ∀ u : Finset H, (∑ i ∈ u, (c i).output).rank ≤ u.card from this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.add_comm]
    exact (rank_sum_le _ _).trans (Nat.add_le_add (c i).output_rank ih)

/-- The first and second tables and the passing candidates imply (18).
Any collection of unchecked, failing, and skipped candidates contributes
at most one per member. Each blocked inactive variable contributes two. -/
theorem rank_le [Fintype J] [DecidablePred good]
    (h : Certificate C L R s t c good passive blocked) :
    (L.map (liftHom m K) * res (C.map (liftHom m K)) (displacement s t) *
      R.map (liftHom m K)).rank ≤ 2 * count blocked + Fintype.card {i // ¬ good i} := by
  let F := mask blocked K + ∑ i : {i // ¬good i}, (c i.val).output
  have hb : F.rank ≤ 2 * count blocked + Fintype.card {i // ¬good i} :=
    (rank_sum_le _ _).trans
      (Nat.add_le_add (rank_mask _).le
        (rank_sum_outputs fun i : {i // ¬good i} => c i.val))
  apply le_trans _ hb
  refine h.checks.symbolic ?_ h.vanished ?_ h.first
  · rintro (_ | i)
    · exact h.inactive
    · exact h.contained _
  · rw [Fintype.sum_option,projection,
      ← Fintype.sum_subtype_add_sum_subtype good (fun i => (c i).output)]
    simp only [tileOut,F]
    abel

theorem gap {n p r : ℕ} [DecidablePred good] {a : Data n p m K}
    {P : Matrix (Fin p) (Fin n) K} (hp : Elim.Pivot (atPoint a s t) r P)
    (h : Certificate (feedback P (u a) (v a))
      (Compress.left (atPoint a s t) P (u a))
      (Compress.right (atPoint a s t) P (v a))
      s t c good passive blocked) :
    Pencil.rank a s ≤ r + (2 * count blocked + Fintype.card {i // ¬ good i}) := by
  rw [gap_formula hp]
  exact Nat.add_le_add_left h.rank_le _

end Certificate
end Rank2.Forest
