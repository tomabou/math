import SEDC.GraphPadding
import SEDC.GraphRecovery
import WeightedEdmonds.Model.Loops

/-!
# Costed graph transformations and recovery

An adjacency matrix is a vector of rows, each a vector of zero/one flags.
All access below uses the individual indexed reads and tabulations of the
program model. The loop stores the target length and the current matrix.
Each iteration computes the length of a candidate deletion.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC
open Cost (Val nb)
open UCost

def graphVal {K : Type} {n : ℕ} (G : Graph n) : Val K :=
  .vec n fun i => .vec n fun j => .flag (G i j = true)

theorem graphVal_height {K : Type} (H : K → ℕ) {n : ℕ} (G : Graph n) :
    (graphVal G).height H ≤ n + 2 := by
  have hn : nb n ≤ n + 2 := (nb_le _).trans (Nat.le_succ _)
  simp only [graphVal, Val.height]
  refine max_le hn (Finset.sup_le fun i _ => max_le hn (Finset.sup_le fun j _ => ?_))
  simp only [Val.flag, Val.height]
  split
  · exact (show nb 1 ≤ 2 by decide).trans (Nat.le_add_left _ _)
  · exact (show nb 0 ≤ 2 by decide).trans (Nat.le_add_left _ _)

theorem graphVal_injective (K : Type) (n : ℕ) :
    Function.Injective (graphVal (K := K) (n := n)) := by
  intro G H he
  funext i j
  have hv := congrArg (fun v : Val K => ((v.get i.val).get j.val).asN) he
  simp only [graphVal, Val.get, dif_pos i.isLt, dif_pos j.isLt, Val.flag, Val.asN] at hv
  cases hg : G i j <;> cases hh : H i j <;> simp [hg, hh] at hv ⊢

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
  {n m : X → ℕ} {G : (x : X) → Graph (n x)}

theorem graphVal_entry (hG : P E (fun x => graphVal (G x)))
    {i j : (x : X) → Fin (n x)}
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    B E (fun x => G x (i x) (j x) = true) := by
  unfold graphVal at hG
  exact (hG.get (i := i) hi).get (i := j) hj

theorem graphVal_of_entries (hn : N E n)
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i j : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
        N D (fun y => (j y).val) → B D (fun y => G (σ y) (i y) (j y) = true)) :
    P E (fun x => graphVal (G x)) := by
  unfold graphVal
  apply P.vec hn
  intro Y σ D e i hi
  apply P.vec (hn.comp e)
  intro Z τ U f j hj
  exact h (e.trans f) (fun z => i (τ z)) j (hi.comp f) hj

theorem padGraph_cost (hn : N E n) (hm : N E m)
    (hG : P E (fun x => graphVal (G x))) :
    P E (fun x => graphVal (padGraph (G x) (m x))) := by
  apply graphVal_of_entries hm
  intro Y σ D e i j hi hj
  apply B.split ((hi.lt (hn.comp e)).and (hj.lt (hn.comp e)))
  · intro Z τ U f h
    let a (z : Z) : Fin (n (σ (τ z))) := ⟨(i (τ z)).val, (h z).1⟩
    let b (z : Z) : Fin (n (σ (τ z))) := ⟨(j (τ z)).val, (h z).2⟩
    have he := graphVal_entry (hG.comp (e.trans f)) (i := a) (j := b) (hi.comp f) (hj.comp f)
    exact he.congr fun z => by simp only [padGraph, dif_pos (h z).1, dif_pos (h z).2, a, b]
  · intro Z τ U f h
    exact (B.const False).congr fun z => iff_of_false id (fun he => h z (padGraph_bounds he))

theorem eraseEdgeAt_cost (hn : N E n) (hG : P E (fun x => graphVal (G x)))
    {k : X → ℕ} (hk : N E k) :
    P E (fun x => graphVal (eraseEdgeAt (G x) (k x))) := by
  apply graphVal_of_entries hn
  intro Y σ D e i j hi hj
  have he := graphVal_entry (hG.comp e) (i := i) (j := j) hi hj
  have hnumber : N D (fun y => arcNumber (i y) (j y)) := hj.add ((hn.comp e).mul hi)
  exact ((hnumber.ne (hk.comp e)).and he).congr fun _ => eraseEdgeAt_iff.symm

/-- Uniform length computation above a fixed dimension threshold. -/
def WideLengthCost (S : Spec) (s : ℕ) : Prop :=
  ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n : X → ℕ}
    (G : (x : X) → Graph (n x)),
    N E n → P E (fun x => graphVal (G x)) → (∀ x, s + 2 < n x) →
      N E (fun x => shortestLength (G x))

/-- Uniform length computation, including empty inputs. -/
def LengthCost (S : Spec) : Prop :=
  ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n : X → ℕ}
    (G : (x : X) → Graph (n x)),
    N E n → P E (fun x => graphVal (G x)) → N E (fun x => shortestLength (G x))

theorem WideLengthCost.all {s : ℕ} (h : WideLengthCost S s) : LengthCost S := by
  intro X χ E n G hn hG
  let m (x : X) := n x + (s + 3)
  have hm : N E m := hn.add (.const (s + 3))
  have hpad := h (fun x => padGraph (G x) (m x)) hm (padGraph_cost hn hm hG)
    (fun x => by dsimp [m]; omega)
  exact ((hn.add (.const 1)).min hpad).congr fun x =>
    (shortestLength_padGraph (G x) (Nat.le_add_right _ (s + 3))).symm

theorem recoverStep_cost (h : LengthCost S) (hn : N E n)
    (hG : P E (fun x => graphVal (G x))) {k target : X → ℕ}
    (hk : N E k) (ht : N E target) :
    P E (fun x => graphVal (recoverStep shortestLength (target x) (k x) (G x))) := by
  have hd := eraseEdgeAt_cost hn hG hk
  have hlen := h (fun x => eraseEdgeAt (G x) (k x)) hn hd
  apply (P.branch (hlen.eq ht) hd hG).congr
  intro x
  simp only [recoverStep]
  split <;> rfl

/-- The test in each loop iteration refers to the length routine realized
by a program in this same model. No oracle operation is added. -/
theorem cost_of_length (h : LengthCost S)
    (G : (x : X) → Graph (n x)) (hn : N E n)
    (hG : P E (fun x => graphVal (G x))) :
    P E (fun x => graphVal (recover shortestLength (G x))) := by
  have ht := h G hn hG
  let state (x : X) (i : ℕ) : Val (S.K (χ x)) :=
    .pair (.nat (shortestLength (G x))) (graphVal (recoverSteps shortestLength (G x) i))
  have hp : P E (fun x => state x (n x * n x)) := by
    apply P.loop (hn.mul hn) (a := state)
    · exact ht.code.pair hG
    · intro Y σ D e i hi _ hv
      have target : N D (fun y => shortestLength (G (σ y))) := ⟨hv.fst, ht.small.comp e⟩
      exact hv.fst.pair (recoverStep_cost h (hn.comp e) hv.snd hi target)
    · exact ⟨_, ht.code.bits.max (hn.small.add (.const 2)).bits,
        fun _ _ _ => max_le_max le_rfl (graphVal_height _ _)⟩
  exact hp.snd

end SEDC
end
