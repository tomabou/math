import FastLDMI.Tier.WeakPrice.Stationary

/-! # The fixed data and running work arrays of the divide and conquer pass -/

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

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}


structure Base (V K : Type) [DecidableEq V] [Fintype V] [Field K] where
  P : Book V K
  Q : Book V K
  bank : Bin V K
  low : Store V K
  L : Polar.Change V K
  full : Matrix V V K
  reads : Matrix V V K
  top : Point V K
  cache : Cache P bank All low L
  mates : Q.mate = P.mate
  offsets : Q.offset = P.offset
  prices : ∀ i, P.pay i ≤ Q.pay i
  alt : Alt full
  between : Between low.m full
  path : Prefix low P.mate (Sectional.diagonal top.m full) top

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

namespace Base
variable (ξ : Base V K)

abbrev cross := Sectional.diagonal ξ.top.m ξ.full
abbrev mate := ξ.P.mate

theorem blank : Blank ξ.mate ξ.cross := blank_between (Track.last ξ.path)
  (aligned_diagonal _ _) (diagonal_alt _ ξ.alt)

theorem alternating : Alt ξ.cross := diagonal_alt _ ξ.alt

theorem clean : Clean ξ.mate ξ.top.m := Track.last ξ.path

theorem ordered : Merges ξ.low.m ξ.top.m := Track.merge ξ.path

theorem diagonal_low : Sectional.diagonal ξ.low.m ξ.cross = 0 := by
  ext i j
  by_cases p : ξ.low.m i = ξ.low.m j
  · rw [diagonal_in p,cross,diagonal_in (ξ.ordered p),ξ.between _ _ p]; rfl
  exact diagonal_out p _

end Base

structure Zone (ξ : Base V K) (m : ℕ) (δ : ℤ) (g : V → V) (w : Tiny.Work V K)
    (M : Polar.Change V K) (A : Matrix V V K) : Prop where
  sweep : Context ξ.P ξ.Q ξ.bank ξ.low w.output ξ.L M ξ.cross A g
  normal : Normal m ξ.bank All w.output
  clear : Clear ξ.bank All w.output δ
  single : ∀ i, ξ.mate i = i → w.output.q i = ξ.low.q i
  links : w.links = Table.inBasis A ξ.full
  extra : w.extra = ξ.reads * A⁻¹
  last : Merges g ξ.top.m
  clean : Clean ξ.mate g

theorem start_zone (u : Tiny.Repair m δ ξ.Q ξ.bank ξ.low w₀.output ξ.L M A)
    (l : w₀.links = Table.inBasis A ξ.full)
    (t : w₀.extra = ξ.reads*A⁻¹) :
    Zone ξ m δ ξ.low.m w₀ M A := by
  have e := clean_cache ξ.cache
  refine ⟨?_,u.normal,u.clear,?_,l,t,ξ.ordered,e⟩
  · refine ⟨ξ.cache,u.cache,ξ.mates,ξ.offsets,ξ.prices,fun _ _ h => h,
      ⟨u.internal,u.roots⟩,u.unit,u.aligned,stationary_of ξ.cache u.cache ξ.mates u.aligned u.law,
      blank_between e u.internal (u.cache.alt (Span.all V)),?_⟩
    rw [ξ.diagonal_low,slide_zero,Matrix.one_mul]
    exact u.law
  exact fun i h => u.single i (by rw [ξ.mates];exact h)

theorem Zone.ordered (v : Zone ξ m δ g w₀ M A) : Aligned ξ.top.m A :=
  v.sweep.groups.coarser v.last

theorem Zone.internal (v : Zone ξ m δ g w₀ M A) :
    Table.inBasis A ξ.cross = Sectional.diagonal ξ.top.m w₀.links := by
  rw [v.links,diagonal_change v.ordered]

end
end FastLDMI.Tier.WeakPrice
