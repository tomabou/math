import NR15.WP.Survival

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}

def band (D : Finset ℕ) (χ : ℕ → Bool) (β : Bool) := if β then dark D χ else D

def costSet (r : ℕ → ℕ) (H S D : Finset ℕ) :=
  H.filter fun i => r i ≠ i ∨ i ∉ S ∨ i ∈ D.image r ∨ ∃ j ∈ H, j ≠ i ∧ r j = i

def wallet (V S : Finset ℕ) (s r : ℕ → ℕ) (χ : ℕ → Bool) (U : Caps) : Caps :=
  fun β => U β ∪ costSet r (band (leaders V s) χ β) S (U β)

theorem mem_band : i ∈ band H χ β ↔ i ∈ H ∧ (β = true → χ i = true) := by
  cases β <;> simp [band,mem_dark]

theorem in_band (x : i ∈ H) : i ∈ band H χ (χ i) := mem_band.mpr ⟨x,id⟩

theorem costSet_fee (e : Coarsens V s r) (o : Heads V s) (z : Heads V r) :
    (costSet r (band (leaders V s) χ β) S D).card +
      2*(band (leaders V r) χ β ∩ S).card ≤
        2*(band (leaders V s) χ β).card + D.card := by
  let H := band (leaders V s) χ β
  let K := band (leaders V r) χ β ∩ S
  have g : K ⊆ H := by
    intro i hi
    obtain ⟨x,y⟩ := mem_band.mp (mem_inter.mp hi).1
    exact mem_band.mpr ⟨e.sub o z x,y⟩
  have h (i) (hi : i ∈ K) : r i = i :=
    (z.leaders_iff.mp (mem_band.mp (mem_inter.mp hi).1).1).2
  have w : costSet r H S D ∩ K ⊆ D.image r ∪ (H \ K).image r := by
    intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    have y := ((mem_filter.mp u).2.resolve_left (not_not.mpr (h _ v))).resolve_left
      (not_not.mpr (mem_inter.mp v).2)
    rcases y with m|⟨j,jh,n,t⟩
    · exact mem_union_left _ m
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨jh,fun jv =>
      n ((h j jv).symm.trans t)⟩,t⟩)
  have u := subset_spent (show costSet r H S D ⊆ H from filter_subset _ H) g w
  have f := card_union_le (D.image r) ((H \ K).image r)
  have i : ((H \ K).image r).card ≤ (H \ K).card := card_image_le
  have j : (D.image r).card ≤ D.card := card_image_le
  have l := card_sdiff_add_card_eq_card g
  change (costSet r H S D).card + 2*K.card ≤ 2*H.card+D.card
  omega

variable {U₀ : Caps}
theorem wallet_fee (e : Coarsens V s r) (o : Heads V s) (z : Heads V r) :
    (wallet V S s r χ U₀ β).card +
      2*(band (leaders V r) χ β ∩ S).card ≤
        2*(band (leaders V s) χ β).card + 2*(U₀ β).card := by
  apply le_trans (Nat.add_le_add_right (card_union_le _ _) _)
  have t := costSet_fee (D:=U₀ β) (S:=S) (χ:=χ) (β:=β) e o z
  omega

theorem wallet_has (v : i ∈ U₀ β) : i ∈ wallet V S s r χ U₀ β := mem_union_left _ v

theorem wallet_old (u : i ∈ leaders V s)
    (v : r i ≠ i ∨ i ∉ S ∨ i ∈ (U₀ (χ i)).image r ∨
     ∃ j ∈ band (leaders V s) χ (χ i), j ≠ i ∧ r j = i) :
    i ∈ wallet V S s r χ U₀ (χ i) := mem_union_right _ (mem_filter.mpr ⟨in_band u,v⟩)

end NR15.WP
