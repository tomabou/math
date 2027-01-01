import FastLDMI.Repair.Layer

/-! # Recognizing an instruction emitted at a positive branch -/
open Matrix Finset
open scoped Matrix
namespace FastLDMI
open Polar
noncomputable section

theorem Polar.Table.Up.before {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S T : Table U K} {N R : Change U K} {D : Finset U} {X : Prop}
    (a : S.Up T D R X) (p : Preserves S.q S.q N) :
    (S.act N).Up T D (R*N⁻¹) X := by
  refine ⟨⟨a.rel.inputs,a.rel.cap,?_⟩,a.approx.right p.inv,fun v =>
    a.finish (Preserves.left v p.inv rfl)⟩
  change R * N⁻¹ * (N*S.map) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc N⁻¹,nonsing_inv_mul _ p.unit,Matrix.one_mul,a.rel.coord]

namespace Arbor
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
  {L M O N : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
  {l : ℤ} {q r : V → ℤ} {f g : V → K}

/-- Equations checked by a branch's bordered solver and by the choice
of the least-price nonzero coordinate of the transformed row. -/
def Reads (P : Input V K) (D : Finset V) (e : U → V)
    (L N : Matrix V V K) (i j : U) (u : V → ℤ) (g : V → K) :=
  ∃ z a, Border (P.mat.submatrix e e) (partOf e D) (L.submatrix e e i) z a ∧
    (z ≠ 0 ∨ a ≠ 0) ∧
    let v := covector (N.submatrix e e) (partOf e D)
      (physicalVec (P.mat.submatrix e e) (L.submatrix e e i) z a)
    Pivots (u ∘ e) v j ∧ g ∘ e = divided j v

structure Renewal (P : Input V K) (C : V → Prop) (D : Finset V) (h k : V)
    (l : ℤ) (L N M : Matrix V V K) (u r : V → ℤ) (g : V → K) : Prop where
  center : C k
  read : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ i j, e i = h → e j = k → Reads P D e L N i j u g
  prices : ∀ i, C i → r i = if i = k then u i + l else u i - l
  map : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ j, e j = k → M.submatrix e e = fan j (g ∘ e) * N.submatrix e e

namespace Renewal
variable (b : Branch P C h q L l f x O) (t : Renewal P C D h k l L N M y.q r g)
  (c : Stamp P Q C D x.q y.q O N (Forest Q C y N))
include t

omit [Fintype V] in
theorem rise (Q : Input V K) (s : Span C e) {j : U} (z : e j = k) :
    (Q.tile e y.q M).rise j l = Q.tile e r M := by
  apply Q.rise
  ext i
  rw [Function.comp_apply,t.prices _ (s.mem i),grow,Function.comp_apply,← z]
  simp only [s.inj.eq_iff]

include b
omit [Fintype V] in
theorem row (s : Span C e) {j : U} (z : e j = k) : Ready (y.q ∘ e) j (g ∘ e) := by
  obtain ⟨i,v⟩ := s.fill _ b.center
  obtain ⟨_,_,_,_,w,t⟩ := t.read s i j v z
  rw [t]; exact w.ready

theorem ready : g k = 1 ∧ ∀ i, C i → g i ≠ 0 → y.q k ≤ y.q i := by
  classical
  have a := t.row b (Span.subtype C) (j:=⟨k,t.center⟩) rfl
  exact ⟨a.unit,fun i p => a.downward ⟨i,p⟩⟩

include c
omit [Fintype V] in
theorem parity (i : V) (p : C i) : r i % 2 = q i % 2 := by
  have := c.parity _ p
  rw [b.prices _ p,t.prices _ p]
  split <;> split <;> omega

omit [Fintype V] in
theorem unit (s : Span C e) : IsUnit (M.submatrix e e).det := by
  obtain ⟨j,z⟩ := s.fill _ t.center
  rw [t.map s j z,det_mul]
  exact (fan_unit (t.row b s z).unit).mul (c.unit s)

end Renewal
end Arbor
end
end FastLDMI
