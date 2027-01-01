import FastLDMI.Global.Spoke.Cost

/-! # Side labels and the exact square budget of a fan -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {D₀ : Finset U} {b₀ : V → Finset V} {r₀ : V → Writer V} {n₀ : U → ℕ}

def Top (C : Finset V) (m : V → V) (h : V) :=
  h ∈ sons C m ∧ ∀ i ∈ sons C m, (part C m i).card ≤ (part C m h).card

variable (sc : Span (Isle.inside C) e) (fr : Badge.Frame X x e s)
    (br : Branch P (Isle.inside C) h q M l₀ φ x L) (best : Top C x.m (e b))

include sc fr in
theorem side :
    Heavy.side s b + (part C x.m (e b)).card = C.card+1 := by
  have d : (univ.filter (fun i => s.hub i = b)).image e = part C x.m (e b) := by
    ext i
    constructor
    · intro r
      obtain ⟨j,p,rfl⟩ := mem_image.mp r
      exact mem_part.mpr ⟨sc.mem j,(fr.hub j).symm.trans (congrArg e (mem_filter.mp p).2)⟩
    intro r
    obtain ⟨j,rfl⟩ := sc.fill _ (mem_part.mp r).1
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
      sc.inj ((fr.hub _).trans (mem_part.mp r).2)⟩,rfl⟩
  rw [Heavy.side,← d,card_image_of_injective _ sc.inj]
  have p := card_filter_add_card_filter_not (s:=univ) (fun i => s.hub i = b)
  rw [card_univ,card sc] at p
  change (univ.filter fun i => s.hub i = b).card + (univ.filter fun i => s.hub i ≠ b).card = C.card at p
  omega

include br best in
theorem max_total (γ : ℕ) :
    total γ C x.m ≤ 100*(γ+1)*C.card*(part C x.m (e b)).card := by
  calc
    total γ C x.m ≤ ∑ i ∈ sons C x.m, 100*(γ+1)*(part C x.m i).card*(part C x.m (e b)).card :=
      sum_le_sum fun i p => by
        rw [amount,pow_two,← mul_assoc]
        exact Nat.mul_le_mul_left _ (best.2 i p)
    _ = _ := by rw [← sum_mul,← mul_sum,partition br.low]

include br best sc fr in
theorem spent (γ : ℕ) :
    20+γ*Fintype.card U*Heavy.side s b + 25*Fintype.card U + total γ C x.m ≤ amount γ C := by
  have d := side (b:=b) sc fr
  have p : (part C x.m (e b)).card + 1 ≤ C.card := decrease br _
  have w : 0 < C.card := card_pos.mpr ⟨_,br.center⟩
  have r := max_total br best γ
  rw [card sc,amount]
  nlinarith only [r,w,Nat.mul_le_mul_left C.card p,Nat.mul_le_mul_left (γ*C.card) p,
    congrArg ((γ*C.card) * ·) d]

end
end FastLDMI.Global.Spoke
