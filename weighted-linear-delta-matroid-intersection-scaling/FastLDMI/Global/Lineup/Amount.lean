import FastLDMI.Global.Lineup.Visit

/-! # Total local solver and archive costs over one script -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Lineup
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage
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

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}

theorem wing_block (a : Block v b S) (u : Live P b.toNode) :
    tally (wing v) (b::S) ≤ tally (weight univ) (b::S) := by
  have t : tally (wing v) (b::S) ≤ b.scope.card := by
    by_cases p : Leaf b.toNode
    · obtain rfl := leaf_case p a.rest
      simp only [Seek.tally,List.map_singleton,List.sum_singleton,wing,Passage.side]
      exact Nat.sub_le ..
    exact (pairs p u a.rest).1
  rw [tally_cons (weight _)]
  simp only [weight,a.first,Bool.false_eq_true,if_false,portion,inter_univ]
  exact t.trans (Nat.le_add_right ..)

theorem wing_blocks (a : Blocks v S blocks) (u : ∀ b ∈ S, Live P b.toNode) :
    tally (wing v) S ≤ tally (weight univ) S := by
  induction a with
  | nil => exact le_rfl
  | cons z _ ih =>
    rw [tally_append,tally_append]
    exact Nat.add_le_add (wing_block z (u _ (List.mem_append_left _ List.mem_cons_self)))
      (ih (fun _ p => u _ (List.mem_append_right _ p)))

def linear (ω : Axis W) (γ : ℕ) := 1500*(ω.len+1)*(γ+1)

theorem local_fee (k : Indexed c₀ b) (h : depth b.toNode ≤ H) (ω : Axis W) :
    stamp ω c₀.γ b ≤ Spoke.fee c₀.γ H * Strip.size b +
      linear ω c₀.γ * (wing c₀.v b + 1) := by
  by_cases t : Leaf b.toNode
  · rw [Passage.stamp,k.simple t];exact Nat.zero_le _
  obtain ⟨p,y⟩ := k.branch t
  rw [Passage.stamp,y,Option.elim_some,writing,(plan_data k t y).1]
  have f : Spoke.fee c₀.γ (depth b.toNode - 1) * b.scope.card ≤
      Spoke.fee c₀.γ H * Strip.size b :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (by omega)))
  unfold Slate.price Clay.price linear
  ring_nf at f ⊢
  omega

theorem total_fee (k : Runnable c₀ S) (h : ∀ b ∈ S, depth b.toNode ≤ H)
    (ω : Axis W) :
    tally (stamp ω c₀.γ) S ≤ Spoke.fee c₀.γ H * tally Strip.size S +
      linear ω c₀.γ * (tally (wing c₀.v) S + S.length) := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons b S ih =>
    obtain ⟨y,k⟩ := List.forall_mem_cons.mp k
    obtain ⟨v,h⟩ := List.forall_mem_cons.mp h
    refine (Nat.add_le_add (local_fee y v ω) (ih k h)).trans_eq ?_
    rw [tally_cons,tally_cons,List.length_cons]
    ring

end
end FastLDMI.Global.Lineup
