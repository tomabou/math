import FastLDMI.Global.Passage.Link

/-! # Bounded widths, count and side volume for recursive segments -/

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


def wing (v : Axis V) (z : Entry V W K) := side v z.toNode

theorem child_link (m : Held c₀ R₀ F₀ A Z) (p : ¬ Leaf A)
    (u : Live P A) (y : descent c₀.v A = some B₁) :
    Adjacent (atStage true R₀ B₁) (atStage true R₀ A) ∧
      ∃ X, Held c₀ R₀ F₀ B₁ X := by
  obtain ⟨_,X,_,z,_,k⟩ := group m p
  obtain ⟨e,_,_,_,v⟩ := Strip.same y u
  obtain ⟨_,_,_,a,h,_⟩ := group (k B₁ y) v
  rw [branch_step y] at z
  exact ⟨a.link z e h.quote,_,k _ y⟩

theorem stages (p : ¬ Leaf b.toNode)
    (u : Live P b.toNode) (e : Chain v b S right) : ∀ c ∈ b::S, ¬ Leaf c.toNode := by
  induction e with
  | final => simpa
  | cons d _ _ ih =>
    obtain ⟨_,_,t,_,q⟩ := Strip.same d u
    exact List.forall_mem_cons.mpr ⟨p,ih q (t.live u)⟩

theorem pairs (p : ¬ Leaf b.toNode) (u : Live P b.toNode) (e : Chain v b S right) :
    tally (wing v) (b::S) ≤ b.scope.card ∧
    (b::S).length ≤ tally (wing v) (b::S) ∧
    (b::S).length ≤ depth b.toNode := by
  induction e with
  | @final b _ _ =>
    obtain ⟨k,z⟩ := branch_strict (v:=v) u p
    simp only [Seek.tally,List.map_singleton,List.sum_singleton,List.length_singleton,wing,side]
    exact ⟨Nat.sub_le ..,Nat.sub_pos_of_lt k,z⟩
  | @cons b c S r d _ z ih =>
    obtain ⟨_,f,t,_,q⟩ := Strip.same d u
    obtain ⟨x,y,h⟩ := ih q (t.live u)
    have w : c.scope.card < b.scope.card := f
    have l := depth_step d u
    rw [tally_cons,wing,side,branch_step d,List.length_cons]
    omega

theorem within_held (m : Held c₀ R₀ F₀ A Z) (w : Within A₁ A) :
    ∃ Y, Held c₀ R₀ F₀ A₁ Y := by
  induction w generalizing Z with
  | self => exact ⟨_,m⟩
  | fork z _ ih =>
    cases m with
    | fork _ k => exact ih (k _ z)

theorem stored (m : Mounted c₀ R₀ F₀ E T) (r : Member E T A) :
    ∃ X, Held c₀ R₀ F₀ A X := by
  obtain ⟨i,e,t⟩ := r
  obtain ⟨_,k,_⟩ := m.2 _ e
  exact within_held k t

end
end FastLDMI.Global.Passage
