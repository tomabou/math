import FastLDMI.Global.Strip.Inherit

/-! # Marginal schedule debt stored with one recursive entry -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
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


def volume (γ : ℕ) (C : Finset V) := (6*γ+5)*2^Depot.level C

theorem volume_floor (γ : ℕ) (C : Finset V) :
    (6*γ+5)*C.card ≤ volume γ C :=
  Nat.mul_le_mul_left _ (Nat.lt_log2_self (n:=C.card)).le

theorem volume_roof (γ : ℕ) (z : 0 < C.card) :
    volume γ C ≤ (12*γ+10)*C.card := by
  unfold volume Depot.level
  rw [pow_succ,mul_comm (2^_),← mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.log2_self_le z.ne')

def impulse (d : Settings V W) (N : ℕ) :=
  d.bands.card * (N^2 * (12*(12*d.γ+10)))

def arrears (d : Settings V W) (N : ℕ) (R : Register V W K) (A : Node V K) :=
  let w := stock d.bands N (volume d.γ A.scope) (K:=K) (V:=W)
  let y := strand d.v R A
  w y - w y.tail

def debit (d : Settings V W) (N : ℕ) (R : Register V W K) (b : Entry V W K) :=
  arrears d N R b.toNode

theorem stock_merge (b : Finset ℕ) (N a : ℕ) (l r : Pack W K) :
    stock b N a l + stock b N a r ≤ stock b N a (l++r) :=
  (Finder.Pressure.plan Stage.test b).merge N a l r

theorem stock_cut (b : Finset ℕ) (N a : ℕ) (l r : Pack W K) :
    stock b N a (l++r) ≤ stock b N a l + stock b N a r + b.card*(N^2*a*11) :=
  (Finder.Pressure.plan Stage.test b).cut N a l r

theorem stock_cap (b : Finset ℕ) (N a : ℕ) (l : Pack W K) :
    stock b N a l ≤ b.card*(N^2*a*l.length) :=
  (Finder.Pressure.plan Stage.test b).cap N a l

theorem accrued (p : ¬ Leaf A) (c₀ : Settings V W) (N : ℕ) (R : Register V W K) :
    stock c₀.bands N (volume c₀.γ A.scope) (strand c₀.v R A) =
    arrears c₀ N R A +
      stock c₀.bands N (volume c₀.γ A.scope) (remainder c₀.v R (descent c₀.v A)) := by
  unfold arrears
  rw [strand_eq _ _ p]
  exact (Nat.sub_add_cancel (le_trans (Nat.le_add_left ..) (stock_merge _ _ _ [_] _))).symm

theorem clear_leaf (p : Leaf A) (c₀ : Settings V W) (N : ℕ) (R : Register V W K) :
    arrears c₀ N R A = 0 := by simp [arrears,strand_nil _ _ p]

theorem toll_roof (c₀ : Settings V W) (N : ℕ) (z : 0 < C.card) :
    c₀.bands.card*(N^2*volume c₀.γ C) + c₀.bands.card*(N^2*volume c₀.γ C*11)
      ≤ impulse c₀ N * C.card := by
  rw [← mul_add]
  apply le_trans (b:=c₀.bands.card * (12 * N^2*volume c₀.γ C))
  · exact le_of_eq (by ring)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (volume_roof c₀.γ z))).trans
  unfold impulse
  exact le_of_eq (by ring)

theorem debit_bound (c₀ : Settings V W) (N : ℕ) (R : Register V W K)
    (y : Live P A) : arrears c₀ N R A ≤ impulse c₀ N * A.scope.card := by
  by_cases v : Leaf A
  · rw [clear_leaf v];exact Nat.zero_le _
  have e := accrued v c₀ N R
  rw [strand_eq _ _ v] at e
  have b := stock_cut c₀.bands N (volume c₀.γ A.scope)
    [atStage true R A] (remainder c₀.v R (descent c₀.v A))
  have u := stock_cap c₀.bands N (volume c₀.γ A.scope) [atStage true R A]
  have t := toll_roof c₀ N (card_pos.mpr ⟨_,y.center⟩)
  simp only [List.singleton_append,List.length_singleton,mul_one] at b u
  omega

end
end FastLDMI.Global.Strip
