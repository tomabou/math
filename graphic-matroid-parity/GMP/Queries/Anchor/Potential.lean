import GMP.Queries.Anchor.Signature

/-!
# Algebraic use of a directory

The potentials occur only in the proof. The algorithm neither
computes a potential nor selects an arbitrary representative.
It uses parity along stored closed walks.
-/

namespace GMP.Queries.Anchor

open Keys (Bit)
open Ordered (Table)

variable {A : Type} {d C L H K : ℕ} {p : Directory} {t : Table}
  {x : Multiset (Entry A d)} {E : Bridge.Config} {V : Multiset (Edge A d)}
  {D : Cuts} {P : Item A → Prop} {r : Item A → Bit} {g : Item A × Tuple (d+1) → Bit}

/-- A sufficient condition stated entirely in the coordinates at
the opening. The two end terms may use different functions. -/
def Correction (D : Cuts) (x : Multiset (Entry A d)) (P : Item A → Prop) (r : Item A → Bit)
    (g : Item A × Tuple (d+1) → Bit) :=
  ∃ f : Entry A d → Bool → Bit,
    (∀ u ∈ x, P u.2.1 → r u.2.1 = g u.2 + f u false + f u true) ∧
    (∀ u ∈ x, P u.2.1 → ∀ v ∈ x, P v.2.1 → ∀ b e, Equivalent D u v b e → f u b = f v e)

theorem Model.potential (m : Model E C L H K x p t) (w : Covers p L H V D)
    (sub : V ≤ graph p t L H K x) (h : Correction D x P r g) :
    ∃ pot, ∀ U ≤ V, (∀ u ∈ U, P u.2.2.2.1) → Bridge.raw U r g pot := by
  classical
  obtain ⟨f,a,s⟩ := h
  have one (i : ℕ) : ∃ z : Bit, ∀ u ∈ x, P u.2.1 → relabel p t L H K u ∈ V →
      ∀ b, vertex p t L H K u b = i → f u b = z := by
    by_cases v : ∃ u ∈ x, P u.2.1 ∧ relabel p t L H K u ∈ V ∧
        ∃ b, vertex p t L H K u b = i
    · obtain ⟨u,e,ok,l,b,j⟩ := v
      exact ⟨f u b,fun _ q live y _ k => s _ q live _ e ok _ b (m.signature w q e y l (k.trans j.symm))⟩
    · exact ⟨0,fun u q live y b k => (v ⟨u,q,live,y,b,k⟩).elim⟩
  choose pot e using one
  refine ⟨pot,?_⟩
  intro U l active u hu
  have uv := Multiset.mem_of_le l hu
  obtain ⟨v,hv,rfl⟩ := graph_iff.mp (Multiset.mem_of_le sub uv)
  have live : P v.2.1 := active _ hu
  have q := a v hv live
  rw [e _ v hv live uv false rfl,e _ v hv live uv true rfl] at q
  exact q

end GMP.Queries.Anchor
