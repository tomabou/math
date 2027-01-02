import NR15.Root.Listen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

def FromPair (R V : Finset ℕ) (A : Columns F) (J : Net.Plan) (P : Finset ℕ) :=
  ∃ u ∈ J, ∃ Q ⊆ R, Pair V A (A u.1) (A u.2) Q ∧ P = insert u.1 Q

theorem from_actual {R' V' N : Finset ℕ} (z : Printed X D x J y L)
    (p : Pruning R V R' V' A₁)
    (a : ∀ i ∈ D, ∀ l ∈ R', l ≠ 1 → A₁ i l = 0)
    (m : y.named ⊆ N) (t : Fits y A₁)
    (g : Registry R' V' X (Symbol.keep D A₁) N A₁ x.link) (d : Symbol.keep D A₁ = Symbol.keep x.live A₁)
    (r : award A₁ L = some P₂) : FromPair R V A₁ J P₂ := by
  induction z with
  | endAt _ => simp [award] at r
  | @step x v y i j J L M f q ih =>
    have e := q.change.1
    have b := f.line _ _ _ A₁ (e.sub.trans m) (e.fits t) a g d
    cases w : award A₁ L with
    | none =>
      obtain ⟨_,u,h⟩ := b.lost w
      rw [award_right (show award A₁ (raises {i} L) = none by rw [award_raise,w]; rfl)] at r
      obtain ⟨x,v,a⟩ := ih m t h u r
      exact ⟨x,.tail _ v,a⟩
    | some P =>
      rw [award_left (show award A₁ (raises {i} L) = some (P ∪ {i}) by rw [award_raise,w]; rfl)] at r
      have q := p.best (b.won w)
      exact ⟨_,.head _,_,q.sub,q.ok,by rw [← Option.some.inj r,union_comm];simp⟩

theorem from_trial {Z : Stages I F} (u : Prepared K f Z x R V X D v η J)
    (z : Course X D x J y L) (r : award (assigned x y v g) L = some P₂) :
    FromPair R V (Sheet.input x v g) J P₂ := by
  let A := assigned x y v g
  let C := Sheet.input x v g
  have s := z.script
  have b := u.backdrop
  have h := u.issued
  have t := s.backdrop h b v g
  have d := from_actual s.trace t.pruning (fun _ m _ l => t.lone _ m _ (t.pruning.rows l))
    (Subset.refl _) (h.fits s.grow v g) (s.beginning h b v g u.native)
    (by rw [h.live]) r
  obtain ⟨w,m,Q,l,q,h'⟩ := d
  refine ⟨w,m,Q,l,?_,h'⟩
  have e (i) (u : i ∈ x.named ∪ D) : A i = C i := h.initial s.grow v g u
  change Pair V C (C w.1) (C w.2) Q
  rw [← e _ (u.named _ m).1,← e _ (u.named _ m).2]
  exact translate_pair (fun _ m => e _ ((union_subset_union b.sub (Subset.refl D)) (b.part ▸ m))) q

end NR15.Root.Loom
