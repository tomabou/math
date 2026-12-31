import Rank2.Internal.AuditInput
import Rank2.Assembly.Theorem

/-! Scope of the computation model. This consequence of the costed
program theorem eliminates every potentially unbounded index register,
array, and type of static auxiliary data. It is a nonuniform conclusion.
The node count is exponential in the depth bound. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit
open Polynomial Pencil Assembly

variable {n p m w : ℕ} {P : ℕ[X]} {full : Bool}

def Solves (full : Bool) (t : Program n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := execute t (fun _ => 0) a
    R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧
      (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2)) ∧
  (∀ a : Data n p m ℚ, Returns full a (execute t bits a) w (P.eval (inputLength a)))

theorem solves_of_works {q : Solver n p m} (hq : Works full q w P) :
    Solves full (bound q w) w P := by
  constructor
  · intro K _ _ a
    obtain ⟨hr,hw,ho⟩ := hq.1 K a
    obtain ⟨hv,hu,_⟩ := bound_exec (fun _ => 0) q a w hw hr
    dsimp only
    rw [hv]
    exact ⟨hr,hu.trans hw,ho⟩
  · intro a
    obtain ⟨hr,hw,hb,ho⟩ := hq.2 a
    obtain ⟨hv,hu,hh⟩ := bound_exec bits q a w hw hr
    unfold Returns
    rw [hv]
    exact ⟨hr,hu.trans hw,hh.trans hb,ho⟩

/-- Only field registers. A literal 0 or 1 costs one, a sum,
difference, product or zero test costs one, a checked division costs
two. Leaves are constants in Fin (min n p + 1) × (Fin m → Bool).
Size refers to the count of all nodes, leaves included. -/
def Standard (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
    ∃ (t : Program n p m) (w : ℕ),
      Solves full t w P ∧ t.depth ≤ w ∧ t.nodes < 2^(w+1) ∧ (w:ℝ) ≤
        D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(exponent full ε))

theorem standard {ε : ℝ} (h : Target ε) : Standard ε := by
  obtain ⟨D,P,hD,ht⟩ := h
  refine ⟨D,P,hD,fun n p m full => ?_⟩
  obtain ⟨q,w,hq,hw⟩ := ht n p m full
  have hd : (bound q w).depth ≤ w := Tree.cut_depth ..
  exact ⟨_,w,solves_of_works hq,hd,(Tree.nodes_bound _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hd)),hw⟩

end Rank2.Audit
