import WLMI.NumberHeight.Compiled
import WLMI.NumberHeight.Arrange
import WLMI.ThreadBits.Mixed

/-! # Feeding the specialized alphabet and the integer settings to the compiled search -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H M S w z₀ x₀ y₀ : ℕ}
open ProductBits (RecipeHeight RecipeCells Entries mapCost)
variable {hn : 0 < N} {v : Recipe K N} {c : ℕ}

open NumberHeight (Size Fits Stored Contains)
open _root_.WLMI.Flag (Alphabet letter)
variable {s : Alphabet K l}

theorem pick (s : Alphabet K l) (i : Fin l) : letter s (fun j => decide (j = i)) = s i := by
  simp [letter,sumRange_eq]

theorem from_letters (h : Letters C.g (letter s) i) (j : Fin l) : Size C.g i (s j) := by
  obtain ⟨t,ht,hs,h⟩ := h
  refine ⟨t,ht,hs,?_⟩
  rintro _ rfl
  rw [←pick s j]
  exact h _

theorem seed_bound (hl : 0 < l) (hn : N ≤ i) (hg : C.g.loss ≤ i)
    (h : Letters C.g (letter s) i) (t : ℕ) :
    NumberHeight.Limits C.g (getSeed t N hl s) (fun _ => 0) i := by
  refine ⟨hn,hg,?_,fun _ => Nat.zero_le _⟩
  intro j
  unfold getSeed
  split
  · exact Size.zero
  · exact from_letters h _

def init (F : Factory) (i : ℕ) := i+F.a*i+F.b*i+F.c*i+i^F.E

theorem init_poly (F : Factory) : ThreadBits.Poly (init F) :=
  (((ThreadBits.Poly.id.add ((ThreadBits.Poly.const F.a).mul .id)).add
    ((ThreadBits.Poly.const F.b).mul .id)).add ((ThreadBits.Poly.const F.c).mul .id)).add
      (ThreadBits.Poly.id.pow F.E)

theorem init_in (F : Factory) (i : ℕ) : i ≤ init F i := by unfold init; omega

theorem initial_settings (C : Machine K) (F : Factory) (ht : t ≤ i) :
    Fits C.g (F.N t) (init F i) settings (F.bounds t) := by
  have hc : t^F.E ≤ 2^init F i := (Nat.pow_le_pow_left ht _).trans
    ((show i^F.E ≤ init F i by unfold init; omega).trans Nat.lt_two_pow_self.le)
  refine ⟨?_,?_,?_,hc,hc⟩
  all_goals apply Nat.pow_le_pow_right (by decide : 0 < 2)
  all_goals exact (Nat.mul_le_mul_left _ ht).trans (by unfold init; omega)

theorem initial_heads (C : Machine K) (F : Factory) (t : ℕ) (hl : 0 < l) (s : Alphabet K l) :
    C.out (tree (headsCode (K:=K) t (F.N t) hl (F.bounds t)).program)
      ((Shape.letters C l).repr s) =
    NumberHeight.encode (X:=settings) C (getSeed t (F.N t) hl s)
      (fun _ : Fin 1 => 0) (F.bounds t) :=
  C.repr (p:=headsCode t (F.N t) hl (F.bounds t))
    (Twin.Proofs.WLMI.Design.headsCode C.link t (F.N t) hl (F.bounds t)) s

end WLMI.ThreadBits.Indexing
