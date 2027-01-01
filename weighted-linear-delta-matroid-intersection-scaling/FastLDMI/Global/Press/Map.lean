import FastLDMI.Global.Press.Sparse

/-! # A reversible stage in ambient addresses -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

def order (D : Layout V U) (s : Slots V) (q : V → ℤ) (p : Bool) :=
  if p then fun r => (s.height (D.localAt r) : ℤ) else q ∘ D.localAt

def sign (δ : Bool) (u : K) := if δ then -u else u

def extend (D : Layout V U) (δ : Bool) (w : Heavy.Band V K) : Heavy.Band U K :=
  ⟨w.priority,w.lo,w.hi,w.bucket,w.key+1,fun r => sign δ (w.coeff (D.localAt r))⟩

def extra (D : Layout V U) (a l : ℤ) (η : V → K) (δ : Bool) : Heavy.Band U K :=
  ⟨false,a,a+2*l,1,0,fun r => sign δ (-(η (D.localAt r)))⟩

def stage (D : Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) (δ : Bool) : Stage U K :=
  ⟨D.liveSet,order D s q,D.keys m,extra D a l η δ :: m.bands.map (extend D δ),
    core D k m η δ⟩

theorem width (D : Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) (δ : Bool) :
    (stage D k s q a l m η δ).width = 2 + 2*m.special.length + m.bands.length := by
  simp only [Stage.width,stage,D.length,List.length_cons,List.length_map]
  omega

include d in
theorem span : (stage D k s q a l m η δ).span r ↔
    ∃ i, r = D.live i ∧ i ∉ m.special := by
  constructor
  · intro h
    have v : r ∈ D.liveSet := h.1
    have z := (mem_filter.mp v).2
    exact ⟨D.localAt r,z.symm,fun p => h.2 (z ▸ d.live_key.mpr p)⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨d.live i,fun p => h (d.live_key.mp p)⟩

include d in
theorem live_order (b : Bool) :
    order D s q b (D.live i) = if b then (s.height i : ℤ) else q i := by
  cases b <;> simp [order,d.left i]

include d in
theorem covers :
    (stage D k s q a l m η δ).covers (extend D δ w) (D.live i) ↔ w.hit s q i := by
  simp only [Stage.covers,stage,extend,Heavy.Band.hit,live_order d]

include d in
theorem cover_extra :
    (stage D k s q a l m η δ).covers (extra D a l η δ) (D.live i) ↔
      a ≤ q i ∧ q i ≤ a+2*l := by
  simp [Stage.covers,stage,extra,live_order d]

include d in
theorem test_hit : (stage D k s q a l m η δ).test.hit L (D.live i) ↔
    touch m s q a l L i := by
  change (∃ w ∈ extra D a l η δ :: m.bands.map (extend D δ),
    w.bucket = L ∧ (stage D k s q a l m η δ).covers w (D.live i)) ↔ _
  simp only [List.mem_cons,List.mem_map,touch,affected,or_and_right,exists_or,
    exists_eq_left,cover_extra d]
  constructor
  · rintro (⟨e,h⟩|⟨_,⟨w,p,rfl⟩,z,h⟩)
    · exact .inr ⟨e.symm,h⟩
    exact .inl ⟨w,p,z,(covers d).mp h⟩
  rintro (⟨w,p,z,h⟩|⟨e,h⟩)
  · exact .inr ⟨_,⟨w,p,rfl⟩,z,(covers d).mpr h⟩
  exact .inl ⟨e.symm,h⟩

include d in
theorem charges :
    Charges (stage D k s q a l m η δ).test D.live s q a l m := by
  intro r p
  obtain ⟨i,rfl,b⟩ := (span d).mp p
  exact ⟨i,rfl,b,fun L => (test_hit d).mp⟩

end
end FastLDMI.Global.Press
