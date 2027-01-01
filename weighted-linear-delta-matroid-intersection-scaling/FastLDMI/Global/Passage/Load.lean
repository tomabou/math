import FastLDMI.Global.Passage.Ready

/-! # A common size envelope for both traversal directions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Passage
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout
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


theorem Segment.allow (s : Segment c₀ R₀ P b S right) :
    ((b.scope.image c₀.d.real).card + mass (along true R₀ (b::S))) ≤
      volume c₀.γ b.scope := by
  have h : mass (along true R₀ (b::S)) ≤ (3*c₀.γ+2)*(2*tally (wing c₀.v) (b::S)) := by
    rw [← mul_assoc]
    unfold Delivery.mass Finder.Inventory.weighted Strip.along
    rw [List.map_map]
    apply Strip.tally_le
    intro z p
    apply (s.one p).1.size.trans
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have k := (branch_strict (v:=c₀.v)
      ((within_cons s.link s.live _ p).live s.live)
      (stages s.first s.live s.link _ p)).1
    unfold wing side
    omega
  have r := (pairs s.first s.live s.link).1
  apply le_trans _ (volume_floor ..)
  exact (Nat.add_le_add card_image_le
    (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r)))).trans_eq (by ring)

theorem Segment.few (s : Segment c₀ R₀ P b S right)
    (phase : Bool) : (along phase R₀ (b::S)).length ≤ depth b.toNode := by
  rw [Strip.along,List.length_map]
  exact (pairs s.first s.live s.link).2.2

theorem Segment.ready (s : Segment c₀ R₀ P b S right)
    (h : depth b.toNode ≤ R*N) :
    Delivery.Suitable N R (c₀.γ+150) c₀.bands (along true R₀ (b::S)).reverse ∧
    Delivery.Suitable N R (c₀.γ+150) c₀.bands (along false R₀ (b::S)) := by
  have q : Delivery.Suitable N R (c₀.γ+150) c₀.bands (along true R₀ (b::S)).reverse := by
    refine ⟨s.ordered,?_,by rw [List.length_reverse];exact (s.few _).trans h⟩
    intro y p
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp p)
    exact (s.one k).1.price
  refine ⟨q,s.twin.valid q ?_⟩
  intro y p
  obtain ⟨c,k,rfl⟩ := List.mem_map.mp p
  exact (s.one k).1.refund

theorem Segment.accrued (s : Segment c₀ R₀ P b S right) (N : ℕ) :
    stock c₀.bands N (volume c₀.γ b.scope) (along true R₀ (b::S)).reverse ≤
      tally (debit c₀ N R₀) (b::S) ∧
    stock c₀.bands N (volume c₀.γ b.scope) (along false R₀ (b::S)) ≤
      tally (debit c₀ N R₀) (b::S) := by
  rw [← s.twin.charge.1]
  rw [Tape.opposite_stock (r:=along true R₀ (b::S)) (by rw [List.map_reverse])]
  exact ⟨(receipt s.link s.live s.first N R₀).1,(receipt s.link s.live s.first N R₀).1⟩

end
end FastLDMI.Global.Passage
