import FastLDMI.Global.Payout.Root

/-! # Partition of the debt into marked and unmarked contributions -/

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

def partBill (D : Finset V) (f : Entry V W K → ℕ) (b : Entry V W K) :=
  if 0 < portion D b.scope then f b else 0

theorem within_cons (s : Chain v b S right) (w : Live P b.toNode) :
    ∀ c ∈ b::S, Within c.toNode b.toNode := by
  induction s with
  | final =>
    intro c y; obtain rfl := List.mem_singleton.mp y; exact .self _
  | cons e f z ih =>
    have t := (Strip.same e w).2.2.1
    intro c y
    rcases List.mem_cons.mp y with rfl|y
    · exact .self _
    exact (ih (t.live w) _ y).trans t

theorem no_bill (s : Chain v b S right) (w : Live P b.toNode)
    (a : ¬ touched D b.scope) (f : Entry V W K → ℕ) :
    tally (partBill D f) (b::S) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply le_trans (tally_le (g:=f) 0 _)
  · simp
  intro c h
  exact (if_neg (show ¬ 0 < portion D c.scope from fun q =>
    a ((touched_iff.mpr q).mono (within_cons s w c h).subset))).le.trans (Nat.zero_le _)

theorem bill_prefix (s : Chain v b S right) (w : Live P b.toNode)
    (a : touched D b.scope) (f : Entry V W K → ℕ) :
    ∃ S₁ mid, Chain v b S₁ mid ∧ (∀ z ∈ S₁, touched D z.scope) ∧
      tally (partBill D f) (b::S) = tally f (b::S₁) := by
  induction s with
  | final e =>
    refine ⟨[],_,.final e,by simp,?_⟩
    simp [Seek.tally,partBill,touched_iff.mp a]
  | @cons b c S r e y z ih =>
    have w₀ := (Strip.same e w).2.2.1.live w
    by_cases t : touched D c.scope
    · obtain ⟨S₁,m,u,p,k⟩ := ih w₀ t
      refine ⟨c::S₁,_,.cons e y u,List.forall_mem_cons.mpr ⟨t,p⟩,?_⟩
      rw [tally_cons,k,tally_cons f b,partBill,if_pos (touched_iff.mp a)]
    refine ⟨[],_,.final e,by simp,?_⟩
    rw [tally_cons,no_bill z w₀ t,tally_cons f,partBill,if_pos (touched_iff.mp a)]
    rfl

def heavyRate (c₀ : Settings V W) (N : ℕ) := c₀.bands.card*(N^3*12)

theorem marked_bound (g : Chain c₀.v b S right) (w : Live P b.toNode)
    (s : Source c₀ P) (p : ¬ Leaf b.toNode)
    (h : touched D b.scope → ∃ α, Burst c₀ R₀ F₀ P D b.toNode α) (N : ℕ) :
    tally (partBill D (debit c₀ N R₀)) (b::S) ≤
      heavyRate c₀ N * portion D b.scope + impulse c₀ N * b.scope.card := by
  by_cases m : touched D b.scope
  · obtain ⟨S₁,y,f,t,u⟩ := bill_prefix g w m (debit c₀ N R₀)
    obtain ⟨α,a⟩ := h m
    have z := a.pay s f w p t
    rw [u]
    apply (receipt f w p N R₀).2.trans
    apply Nat.add_le_add_right
    have k := z.fund c₀.bands N (volume c₀.γ b.scope)
    rw [Tape.opposite_stock (r:=along true R₀ (b::S₁)) (by rw [List.map_reverse])] at k
    exact k.trans_eq (by simp only [heavyRate,mul_assoc])
  rw [no_bill g w m];exact Nat.zero_le _

end
end FastLDMI.Global.Payout
