import FastLDMI.Global.Payout.Plan

/-! # Discharging retired debt over an entire update -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Payout
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

open Finder.Pressure Finder.Shadow
variable {α θ : Wave W}

theorem leaf_case (q : Leaf b.toNode) (s : Chain v b S right) : S = [] := by
  cases s with
  | final => rfl
  | cons e =>
    have p : descent v b.toNode = none := by
      cases k : b.tree <;> simp only [descent,k,Leaf] at q ⊢ <;> first | rfl | contradiction
    rw [p] at e;cases e

theorem block_bill (g : Block c₀.v b S) (w : Live P b.toNode)
    (s : Source c₀ P)
    (h : touched D b.scope → ¬ Leaf b.toNode → ∃ α, Burst c₀ R₀ F₀ P D b.toNode α)
    (N : ℕ) :
    tally (partBill D (debit c₀ N R₀)) (b::S) ≤
      heavyRate c₀ N * weight D b + impulse c₀ N * weight univ b := by
  by_cases q : Leaf b.toNode
  · rw [leaf_case q g.rest]
    simp [Seek.tally,partBill,debit,clear_leaf q]
  have m := marked_bound (D:=D) g.rest w s q (fun y => h y q) N
  simpa only [weight,g.first,Bool.false_eq_true,if_false,portion,inter_univ] using m

theorem all_blocks (g : Blocks c₀.v S blocks) (w : Forest P (inside univ) T L)
    (s : Source c₀ P) (h : Covers c₀ R₀ F₀ P T D)
    (u : ∀ b ∈ S, Member univ T b.toNode) (N : ℕ) :
    tally (partBill D (debit c₀ N R₀)) S ≤
      heavyRate c₀ N * tally (weight D) S + impulse c₀ N * tally (weight univ) S := by
  induction g with
  | nil => exact Nat.zero_le _
  | @cons b S T l x y ih =>
    have v := u b (List.mem_append_left _ List.mem_cons_self)
    have p := block_bill x (v.live w) s (fun p f => h _ v f p) N
    have q := ih (fun _ k => u _ (List.mem_append_right _ k))
    simp only [tally_append,mul_add,add_add_add_comm (heavyRate c₀ N * _) _ (impulse c₀ N * _) _]
    refine Nat.add_le_add ?_ q
    rw [tally_cons,tally_cons]
    exact p.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
      (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))

def allowance (c₀ : Settings V W) (N cover dropped : ℕ) :=
  heavyRate c₀ N * ((Depot.level (univ : Finset V)+1)*cover) +
  impulse c₀ N * ((Depot.level (univ : Finset V)+1)*Fintype.card V) + impulse c₀ N*dropped

theorem cap (a : Whole c₀.v c₀.γ c₀.d univ T S)
    (w : Forest P (inside univ) T L)
    (s : Source c₀ P) (h : Covers c₀ R₀ F₀ P T D)
    (N : ℕ) (keep : Mask V) :
    tally (spent keep (debit c₀ N R₀)) S ≤
      allowance c₀ N D.card (dropped D keep T) := by
  apply (split_total a w keep D N R₀).trans
  unfold allowance
  rw [fine_equal a w]
  apply Nat.add_le_add_right
  apply (all_blocks (grouped (entire a)) w s h (fun _ p => (a.locate p).2) N).trans
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (weight_bound a w _))
    (Nat.mul_le_mul_left _ (count_area a w))

end
end FastLDMI.Global.Payout
