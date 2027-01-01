import FastLDMI.Tier.Weak.Restore

/-! # A common-width answer on the original real space -/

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


def Compatible (p q : V → ℤ) (F : Matrix V V K) :=
  ∀ ⦃i j⦄, F i j ≠ 0 → 0 ≤ p i + q j

structure Answer (P : Book V K) (x y : Store V K) (L M : Polar.Change V K)
    (g : V → V) (p : V → ℤ) (F : Matrix V V K) (b : ℕ) (A : Matrix V V K) : Prop where
  total : slide y.B * M = Polar.basis A * (slide x.B * L)
  unit : IsUnit A.det
  back : Respects x.q (fun i => y.q i + 2*b) A⁻¹
  loc : LocalTo g A
  fit : Compatible p y.q (F*A⁻¹)
  fixed : Stationary P.mate A
  blank : Blank P.mate y.B
  same : ∀ i, P.mate i = i → y.q i = x.q i
  row : ∀ i, Idle g (singles P.mate) i → ∀ j, A i j = (1:Matrix V V K) i j
  col : ∀ i, Idle g (singles P.mate) i → ∀ j, A j i = (1:Matrix V V K) j i
  price : ∀ i, Idle g (singles P.mate) i → y.q i = x.q i
  root : ∀ i, Idle g (singles P.mate) i → y.m i = x.m i
  stay : ∀ i, Idle g (singles P.mate) i → x.m i = i → y.nodes i = x.nodes i

variable (v : Query m δ P Y x L g p F b) (w : Cache P Y All y M)
    (k : Travel P (attach P.mate x p F b) y L M g (singles P.mate) p b A)

include k in
theorem loss : Respects x.q (fun i => (restore P.mate x y).q i + 2*b) A⁻¹ := by
  intro i j n
  have h := k.fixed.inverse k.unit
  change x.q i ≤ returnQ P.mate x.q y.q j + 2*b
  by_cases r : P.mate j = j
  · have t : i = j := by simpa [h.col _ r,Matrix.one_apply] using n
    subst i
    simp [returnQ,r]
  have u : P.mate i ≠ i := by
    intro a
    have t : i = j := by simpa [h.row _ a,Matrix.one_apply] using n
    exact r (t ▸ a)
  have e : prices P.mate x.q p b i ≤ y.q j + 2*b := k.back n
  simpa [prices,returnQ,r,u] using e

include v w k

theorem answered : Compatible p (restore P.mate x y).q (F*A⁻¹) := by
  intro i j n
  obtain ⟨h,c⟩ := ((k.fixed.inverse k.unit).preserve v.rows) n
  have t : y.B i j ≠ 0 := by
    rw [test_rows v.cache w v.blank v.rows k.total k.fixed k.unit h]
    exact n
  have a := w.price _ _ trivial trivial t
  rw [k.low _ (in_singles.mpr h)] at a
  change 0 ≤ p i + returnQ P.mate x.q y.q j
  rw [returnQ,if_neg c]
  omega

theorem answer : Answer P x (restore P.mate x y) L M g p F b A := by
  refine ⟨?_,k.unit,loss k,k.loc,answered v w k,k.fixed,blank_diag (w.alt (Span.all V)) _,
    ?_,fun i d => k.row _ (.inr d),fun i d => k.col _ (.inr d),?_,k.root,k.stay⟩
  · have e := remove_blank v.cache w v.blank v.rows k.total k.fixed k.unit
    have d := remove (X:=y.B) (w.alt (Span.all V)) e ((k.fixed.inverse k.unit).preserve v.rows)
    change slide (Sectional.diagonal (tag P.mate) y.B) * M = _
    rw [d]
    exact cancel v.rows k.total k.fixed k.unit
  · intro i d
    exact if_pos d
  intro i d
  have r : P.mate i ≠ i := fun h => d i (in_singles.mpr h) rfl
  change returnQ P.mate x.q y.q i = _
  rw [returnQ,if_neg r,k.price _ d]
  exact if_neg r

end
end FastLDMI.Tier.Weak
