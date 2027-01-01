import FastLDMI.Repair.Singleton

/-! # Restricting an equality support to the correct child -/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h : V} {e : U → V}
  {q : V → ℤ} {L M : Matrix V V K} {x : Bed V K} {D : Finset V}
  {l : ℤ} {f : V → K} {k : U}

abbrev slices (P : Input V K) (e : U → V) (x : Bed V K) (L : Matrix V V K) :=
  P.parts e x.q L (name (x.m ∘ e))

namespace Surface
variable (a : Surface P C x L) (s : Span C e)
include a s

theorem reserve :
    (Table.join (name (x.m ∘ e)) (slices P e x L)).act (slide (x.B.submatrix e e)) =
    P.reserve e x.q L := by
  apply P.combine
  · exact fun i j u => name_eq.mpr (a.mates s i j u)
  · exact fun _ _ n => name_eq.mpr (a.localMap s n)
  · exact a.unit s
  rw [a.contact s]
  ext i j
  simp [exterior]

omit [Fintype V] in
theorem parts_safe (b : Alt P.mat) (j : Names (x.m ∘ e)) :
    (slices P e x L j).Safe := (a.named s j).reserve_safe (a.child s j) b

theorem reserve_safe (b : Alt P.mat) : (P.reserve e x.q L).Safe := by
  rw [← a.reserve s]
  exact (Table.safe_join (a.parts_safe s b)).act (slide_count (a.skew s b))
    (slide_preserves (a.skew s b) (a.allowed s))

theorem descend (b : Alt P.mat) (z : (P.reserve e x.q L).Attains (partOf e D))
    (j : Names (x.m ∘ e)) :
    (slices P e x L j).Attains (partOf (fun i : Part (name (x.m ∘ e)) j => e i.val) D) := by
  rw [← a.reserve s] at z
  have c := z.unact (slide_preserves (a.skew s b) (a.allowed s))
    (Table.safe_join (a.parts_safe s b))
  rw [← partOf_cut]
  exact c.child (a.parts_safe s b) j

end Surface

namespace Branch
variable (a : Branch P C h q L l f x M) (s : Span C e) (p : e k = h)
include a s p

theorem attains (z : (P.reserve e q L).Attains (partOf e D)) :
    Table.Rise (P.tile e x.q L) (partOf e D) k l := by
  rw [Input.reserve_eq s a.ordinary,← a.rise s p] at z
  exact ⟨a.positive,a.base s,a.good s p,z⟩

omit p in
theorem descend (b : Alt P.mat) (z : (P.reserve e q L).Attains (partOf e D)) :
    (P.reserve e x.q M).Attains (partOf e D) := by
  obtain ⟨k,p⟩ := s.fill _ a.center
  have z₀ := (a.attains s p z).tight.unrise (a.base s) a.positive
  rw [← a.lower s p,← Input.reserve_eq s a.ordinary] at z₀
  exact z₀.unact (a.row s p).compatible.preserves (a.low.reserve_safe s b)

end Branch
end
end FastLDMI.Arbor
