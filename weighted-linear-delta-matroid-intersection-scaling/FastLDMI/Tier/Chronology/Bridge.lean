import FastLDMI.Tier.Chronology.Decrease

/-! # Every partial join uses a restriction of the stored filtered contacts -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}

structure Bridge (s : ℕ) (σ : V → V) (y : Traverse.State V K) (X A : Matrix V V K)
    (g k : V → V) (h : V) (q : V → ℤ) : Prop where
  family : Family g k h
  first : Clean σ g
  last : Clean σ k
  real : σ h ≠ h
  alt : Alt X
  unit : IsUnit A.det
  aligned : Aligned g A
  price : Respects (-q) q (Sectional.enter g k (Table.inBasis A X))
  drift : Drift y.q ⟨g,q,A⟩ s

def extra (A : Matrix V V K) (e : Traverse.Entry V K) (X : Matrix V V K) :=
  Aᵀ * contact e * A + X

theorem new_bridge (o : Opens s a b P x L h l z N)
    (w : Traverse.Valid (policy s) (descend x h l z) n R)
    (t : Summary s P y M es (descend x h l z) (splice x.m h L N) A X) :
    Bridge s P.mate y (extra A (write x h l z) X) A (descend x h l z).m x.m h
      (descend x h l z).q := by
  have k := o.advance w t
  refine ⟨family o,t.track.last,o.price.last,o.link.ordinary _ o.opened.fixed,k.alt,
    t.track.unit,t.track.aligned,?_,t.strength.drift w _⟩
  rw [enter_congr o.finer t.track.aligned,Sectional.enter,extra,whole k.aligned,
    combine o.border t.track.aligned t.aligned,add_sub_cancel_right,Table.inBasis,
    ←Matrix.mul_assoc,←Matrix.mul_assoc,←transpose_mul,mul_nonsing_inv _ t.track.unit,
    transpose_one,Matrix.one_mul,Matrix.mul_assoc,mul_nonsing_inv _ t.track.unit,Matrix.mul_one]
  exact o.contacts

theorem filtered_partial (a : Partial g k h τ) (b : Partial g k h τ₀)
    (e : Merges τ τ₀) (v : Respects (-q) q (Sectional.enter g k X)) :
    Respects (-q) q (Sectional.enter τ τ₀ X) := by
  intro i j n
  have r := enter_align e X n
  have t : τ i ≠ τ j := fun u => n (enter_between e _ _ _ u)
  have z : g i ≠ g j := fun u => t (a.change u)
  apply v
  rw [Sectional.enter,Matrix.sub_apply,diagonal_in (b.next r),diagonal_out z,sub_zero]
  rwa [Sectional.enter,Matrix.sub_apply,diagonal_in r,diagonal_out t,sub_zero] at n

namespace Bridge
variable (d₀ : Bridge s σ y X A g k h q)
include d₀

theorem join (a : Partial g k h τ) (b : Partial g k h τ₀) (v : Merges τ τ₀) :
    After σ X ⟨τ,q,A⟩ ⟨τ₀,q,A⟩ := by
  have p := a.clean d₀.first d₀.last d₀.real
  have r := b.clean d₀.first d₀.last d₀.real
  have z := enter_alt τ τ₀ (Table.inBasis_alt d₀.alt A)
  have u := enter_align v (Table.inBasis A X)
  simp only [After,slab,mul_nonsing_inv _ d₀.unit,←enter_congr v (d₀.aligned.coarser a.change)]
  exact WeakPrice.Track.join p r v z (blank_between r u z) u
    (filtered_partial a b v d₀.price) (by simp) (Aligned.one _) (fixed_one _) (Respects.one _)

end Bridge
end
end FastLDMI.Tier.Chronology
