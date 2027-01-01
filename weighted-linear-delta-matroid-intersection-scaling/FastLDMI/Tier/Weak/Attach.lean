import FastLDMI.Tier.Weak.Body

/-! # A legal simultaneous query with arbitrary row labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


structure Query (m : ℕ) (δ : ℤ) (P : Book V K) (Y : Bin V K)
    (x : Store V K) (L : Polar.Change V K) (g : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) : Prop where
  cache : Cache P Y All x L
  normal : Normal m Y All x
  clear : Clear Y All x δ
  place : Place x g
  margin : (2:ℤ)*b ≤ δ
  blank : Blank P.mate x.B
  rows : Rows P.mate F
  loc : LocalTo g F
  initial : ∀ i j, F i j ≠ 0 → 0 ≤ p i + b + x.q j
  wp : WP3 P (slide (splice F + x.B) * L) p

namespace Query
variable (v : Query m δ P Y x L g p F b)
include v

theorem price : Respects (-(prices P.mate x.q p b)) (prices P.mate x.q p b) (splice F) := by
  refine Rows.price v.rows ?_
  intro i j n
  obtain ⟨a,d⟩ := v.rows n
  rw [prices,if_pos a,prices,if_neg d]
  exact v.initial _ _ n

theorem pairs : Respects (-(prices P.mate x.q p b)) (prices P.mate x.q p b) x.B := by
  intro i j n
  have a : P.mate i ≠ i := fun w => n (v.blank _ w _)
  have d : P.mate j ≠ j := fun w => n (v.blank.zero (v.cache.alt (Span.all V)) w _)
  rw [Pi.neg_apply,prices,if_neg a,prices,if_neg d]
  exact v.cache.price _ _ trivial trivial n

theorem schedule : Schedule m δ P Y (attach P.mate x p F b) L g (singles P.mate) p b := by
  refine ⟨?_,v.normal,v.clear,?_,v.margin,fun _ h => in_singles.mp h,?_,?_,v.wp⟩
  · have e : Cache P Y All (set x (prices P.mate x.q p b) x.B) L := by
      refine reset v.cache ?_ (v.cache.alt (Span.all V)) ?_ v.pairs
      · intro i n; simp [prices,n]
      exact fun i j t => by_contra fun n => v.cache.border _ _ trivial trivial n t
    exact Tiny.prepend e (splice_alt F) (v.rows.between (x:=x) v.cache) v.price
  · have e : LocalTo g (splice F) := by
      rw [splice,sub_eq_add_neg]
      exact v.loc.add v.loc.tr.neg
    exact ⟨e.add v.place.contact,v.place.root⟩
  · intro i t
    change p i ≤ prices P.mate x.q p b i
    simp [prices,t]
  intro i t
  change prices P.mate x.q p b i = _
  rw [prices,if_pos (in_singles.mp t)]

end Query

end
end FastLDMI.Tier.Weak
