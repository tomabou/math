import FastLDMI.Global.Strip.Impulse

/-! # Exact debt of a contiguous segment of a single band -/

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


@[simp] theorem along_cons (phase : Bool) (R : Register V W K)
    (b : Entry V W K) (S : Script V W K) :
    along phase R (b::S) = atStage phase R b.toNode :: along phase R S := rfl

theorem balance (p : Chain c₀.v b S right) (v : Live P b.toNode)
    (y : ¬ Leaf b.toNode) (N : ℕ) (R : Register V W K) :
    strand c₀.v R b.toNode = along true R (b::S) ++ remainder c₀.v R right ∧
    stock c₀.bands N (volume c₀.γ b.scope) (strand c₀.v R b.toNode) =
      tally (debit c₀ N R) (b::S) +
      stock c₀.bands N (volume c₀.γ b.scope) (remainder c₀.v R right) := by
  induction p with
  | final e =>
    subst_vars
    refine ⟨strand_eq _ _ y,?_⟩
    rw [tally_cons,show tally (debit c₀ N R) [] = 0 from rfl,add_zero]
    exact accrued y _ _ _
  | @cons b c S r e _ z ih =>
    obtain ⟨_,_,t,h,u⟩ := same e v
    obtain ⟨s,g⟩ := ih (t.live v) u
    constructor
    · rw [strand_eq _ _ y,e,along_cons,List.cons_append]
      exact congrArg (List.cons _) s
    rw [accrued y,e,tally_cons,add_assoc]
    change Depot.level c.scope = Depot.level b.scope at h
    have x : volume c₀.γ c.scope = volume c₀.γ b.scope := by simp [volume,h]
    rw [x] at g
    exact congrArg (fun i => debit c₀ N R b + i) g

theorem receipt (p : Chain c₀.v b S right) (v : Live P b.toNode)
    (y : ¬ Leaf b.toNode) (N : ℕ) (R : Register V W K) :
    stock c₀.bands N (volume c₀.γ b.scope) (along true R (b::S)) ≤
      tally (debit c₀ N R) (b::S) ∧
    tally (debit c₀ N R) (b::S) ≤
      stock c₀.bands N (volume c₀.γ b.scope) (along true R (b::S)) +
      impulse c₀ N*b.scope.card := by
  obtain ⟨s,e⟩ := balance p v y N R
  rw [s] at e
  have a := stock_merge c₀.bands N (volume c₀.γ b.scope)
    (along true R (b::S)) (remainder c₀.v R right)
  have x := stock_cut c₀.bands N (volume c₀.γ b.scope)
    (along true R (b::S)) (remainder c₀.v R right)
  have u := toll_roof c₀ N (C:=b.scope) (card_pos.mpr ⟨_,v.center⟩)
  omega

theorem debit_transfer (N : ℕ) (c₀ : Settings V W) (o : Forest P (inside E) T L)
    (n : Forest Q (inside E) T' M) (g : Retained D E T T' keep)
    (r : ∀ A, Windowed.Active keep A → board R₁ A = board R₀ A)
    (w : Member E T A) (u : Member E T' B₁) (f : Match D A B₁) :
    arrears c₀ N R₁ B₁ = arrears c₀ N R₀ A := by
  simp only [arrears,retain c₀.v o n g r w u f,f.scope]

end
end FastLDMI.Global.Strip
