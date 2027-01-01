import FastLDMI.Forest.View

/-!
# A pending record in hyperbolic coordinates

The stored linear map acts on column vectors, so its matrix is the
transpose of the row-coordinate convention in (V1). Both singleton
turns use the positive swap. Cross terms of the price-preserving
diagonal blocks are exact over any field.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}

structure Packet (V K : Type) where
  initial : V
  hub : V
  linear : Matrix V V K
  skew : Matrix V V K

def Strict (q : V → ℤ) (W : Matrix V V K) :=
  ∀ ⦃i j⦄, W i j ≠ 0 → 0 < q i + q j

omit [Fintype V] [DecidableEq V] in
theorem Strict.filter (h : Strict q W) : Respects (-q) q W := by
  intro i j e
  have := h e
  simp only [Pi.neg_apply]
  omega

omit [Fintype V] [DecidableEq V] in
theorem Strict.tight_zero (h : Strict q W) : tight q W = 0 := by
  ext i j
  by_contra ne
  change lead (-q) q W i j ≠ 0 at ne
  have e := lead_weight ne
  rw [lead_eq e] at ne
  have := h ne
  simp only [Pi.neg_apply] at e
  omega

namespace Packet

variable (B : Packet V K)

def source (p : V → ℤ) := flipPrice p {B.initial}
def target (p : V → ℤ) := flipPrice (B.source p) {B.hub}
def offset (p : V → ℤ) := p B.initial + B.source p B.hub

def change :=
  turn K {B.hub} * (slide B.skew * basis B.linear) * turn K {B.initial}

def exactMap (p : V → ℤ) :=
  turn K {B.hub} * basis (lead (B.source p) (B.source p) B.linear) * turn K {B.initial}

structure Valid (p : V → ℤ) : Prop where
  basis : Compatible (B.source p) (B.source p) B.linear
  alt : Alt B.skew
  strict : Strict (B.source p) B.skew

def apply (S : Table V K) : Table V K where
  legal := S.legal
  fee J := S.fee J - B.offset S.q
  q := B.target S.q
  map := B.change * S.map

theorem cap (S : Table V K) (J : Finset V) :
    (B.apply S).cap J = S.cap J := by
  have eq : ∑ i, B.target S.q i = (∑ i, S.q i) - 2*B.offset S.q := by
    rw [target,flip_sum,source,flip_sum]
    simp only [offset,source,cost,sum_singleton]
    omega
  simp only [apply,Table.cap,eq]
  omega

theorem state (S : Table V K) (J : Finset V) :
    (B.apply S).state J = B.change * S.state J := Matrix.mul_assoc ..

variable {B}

theorem Valid.preserves (v : B.Valid p) : Preserves (B.target p) p B.change :=
  ((turn_preserves _ _ _).mul ((slide_preserves v.alt v.strict.filter).mul
    v.basis.preserves)).mul (turn_preserves _ _ _)

theorem Valid.exactMap (v : B.Valid p) :
    lead (price (B.target p)) (price p) B.change = B.exactMap p := by
  have s := slide_preserves v.alt v.strict.filter
  have t := turn_preserves K (B.source p) {B.hub}
  have u : Preserves (B.source p) p (turn K {B.initial}) := turn_preserves ..
  have e : lead (price (B.source p)) (price p) (turn K {B.initial}) =
      turn K {B.initial} := turn_weight ..
  rw [change,target,(t.mul (s.mul v.basis.preserves)).filtered.lead_mul u.filtered,
    t.filtered.lead_mul (s.mul v.basis.preserves).filtered,
    s.filtered.lead_mul v.basis.preserves.filtered,e,turn_weight,v.basis.lead_basis,
    lead_slide,v.strict.tight_zero,slide_zero,Matrix.one_mul]
  rfl

theorem Valid.safe (v : B.Valid S.q) (ok : S.Safe) : (B.apply S).Safe := by
  refine ⟨v.preserves.toIso.mul ok.iso,?_⟩
  intro J j
  rw [cap,state]
  exact (ok.bound _ j).map (ok.plane _) v.preserves

theorem Valid.exact (v : B.Valid S.q) (e : S.Exact J P) :
    (B.apply S).Exact J (B.exactMap S.q * P) := by
  rw [Table.Exact,cap,state,← v.exactMap]
  exact Layer.map e v.preserves

end Packet
end
end FastLDMI.Polar.Frontier
