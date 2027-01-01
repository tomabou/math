import FastLDMI.Tier.WeakPrice.Shield

/-! # The old legal input and the current forest in the same physical coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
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

variable {w l : ℤ} {k : V → V}


structure Context (P Q : Book V K) (Y : Bin V K)
    (x y : Store V K) (L M : Polar.Change V K) (X A : Matrix V V K) (g : V → V) : Prop where
  old : Cache P Y All x L
  now : Cache Q Y All y M
  mates : Q.mate = P.mate
  offsets : Q.offset = P.offset
  monotone : ∀ i, P.pay i ≤ Q.pay i
  fibers : Merges x.m g
  here : Place y g
  unit : IsUnit A.det
  groups : Aligned g A
  fixed : Stationary P.mate A
  blank : Blank P.mate y.B
  law : slide y.B * M = Polar.basis A * (slide (Sectional.diagonal g X) * L)

structure Test (y : Store V K) (σ g : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) : Prop where
  rows : Rows σ F
  loc : Aligned g F
  initial : ∀ i j, F i j ≠ 0 → 0 ≤ p i + b + y.q j

def Supported (x : Store V K) (σ g : V → V) (X F : Matrix V V K) (p : V → ℤ) :=
  ∀ {i j}, PairAt σ i j → g i = g j → Shield x σ X F p (fun z => g z = g i) i

namespace Context
variable (v : Context P Q Y x y L M X A g) (r₀ : Test y P.mate g p F b)
include v

theorem same (j : Q.paired id J) : P.paired id J := by
  intro i h
  obtain ⟨k,a,e,t⟩ := j i h
  change id k = Q.mate (id i) at e
  rw [v.mates] at e
  exact ⟨k,a,e,t⟩

theorem increase (c : V → Prop) (J : Finset V) : fee c P J ≤ fee c Q J := by
  rw [fee,fee,v.offsets]
  exact sub_le_sub (sum_le_sum fun i _ => v.monotone i) le_rfl
  
include r₀

theorem add_tests :
    slide (splice F + y.B) * M =
      Polar.basis A * (slide (splice (F*A) + Sectional.diagonal g X) * L) := by
  rw [←slide_mul,Matrix.mul_assoc,v.law,←Matrix.mul_assoc,slide_basis v.unit,
    v.fixed.splice_act r₀.rows,Matrix.mul_assoc,←Matrix.mul_assoc (slide _),slide_mul]

theorem admissible : Cache Q Y All (attach P.mate y p F b) M ∧
    Place (attach P.mate y p F b) g := by
  have l : Respects (-(prices P.mate y.q p b)) (prices P.mate y.q p b) (splice F) := by
    refine Rows.price r₀.rows ?_
    intro i j n
    obtain ⟨a,d⟩ := r₀.rows n
    rw [prices,if_pos a,prices,if_neg d]
    exact r₀.initial _ _ n
  have r : Respects (-(prices P.mate y.q p b)) (prices P.mate y.q p b) y.B := by
    intro i j n
    have a : P.mate i ≠ i := fun w => n (v.blank _ w _)
    have d : P.mate j ≠ j := fun w => n (v.blank.zero (v.now.alt (Span.all V)) w _)
    rw [Pi.neg_apply,prices,if_neg a,prices,if_neg d]
    exact v.now.price _ _ trivial trivial n
  have k : Cache Q Y All (Weak.set y (prices P.mate y.q p b) y.B) M := by
    refine Weak.reset v.now ?_ (v.now.alt (Span.all V)) ?_ r
    · intro i n; rw [v.mates] at n; exact if_neg n
    exact fun i j t => by_contra fun n => v.now.border _ _ trivial trivial n t
  have f : Rows Q.mate F := v.mates.symm ▸ r₀.rows
  have h : LocalTo g F := r₀.loc
  have s : LocalTo g (splice F) := by
    rw [splice,sub_eq_add_neg]; exact h.add h.tr.neg
  exact ⟨Tiny.prepend k (splice_alt _) (f.between k) l, s.add v.here.contact,v.here.root⟩

theorem wp (s : Supported x P.mate g X (F*A) p) :
    WP3 Q (slide (splice F + y.B) * M) p := by
  intro i j d h k J t
  have a : PairAt Q.mate i j := ⟨h,k,d⟩
  have u : PairAt P.mate i j := v.mates ▸ a
  obtain ⟨cache,place⟩ := v.admissible r₀
  have w := same_label cache place a t
  have y := local_charge cache place a t
  rw [v.add_tests r₀] at t
  have f := admits_of_basis t
  have i₀ := shielded v.old v.fibers (r₀.loc.mul v.groups) u w
    ⟨v.same f.1,f.2⟩ (s u w)
  have k₀ := (v.increase _ J).trans y
  omega

theorem query (s : Supported x P.mate g X (F*A) p)
    (r : Normal m Y All y) (u : Clear Y All y δ) (e : (2:ℤ)*b ≤ δ) :
    Query m δ Q Y y M g p F b := by
  have w := v.wp r₀ s
  refine ⟨v.now,r,u,v.here,e,?_,?_,r₀.loc,r₀.initial,w⟩
  · rw [v.mates]; exact v.blank
  rw [v.mates]; exact r₀.rows

end Context

end
end FastLDMI.Tier.WeakPrice
