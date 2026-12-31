import NR53.Layout

/-! P.4.3. Multilinear expansion at the level of nonvanishing.
All coefficients are witnessed by actual subsets of pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset
variable {F I U H V : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] [Fintype V] {D : Family F I U} (R : Hubs D H)
  (z : I → F)

def port (T : Finset U) (x : Ports T) : I :=
  if x.2 then R.hub (R.tag x.1.1) else R.tip x.1.1

def names (T : Finset U) (f : V → Option (Option I)) :=
  Sum.elim (old ∘ R.port T) f

def displays (T : Finset U) (f : V → Option (Option I)) :=
  Regular ((D.display z 0).submatrix (R.names T f) (R.names T f))

omit [Fintype U] [Fintype V] in
theorem name_add [DecidableEq U] (i : U) (T : Finset U) (f : V → Option (Option I))
    (x : Ports T ⊕ Option (Option V)) :
    R.names (insert i T) f (addIndex i T x) = R.names T (R.addPair i f) x := by
  rcases x with ⟨_,_⟩|(_|_|_) <;> rfl

theorem displays_add [DecidableEq U] {i : U} {T : Finset U} (h : i ∉ T)
    (f : V → Option (Option I)) :
    R.displays z (insert i T) f ↔ R.displays z T (R.addPair i f) :=
  relabel _ _ _ (Equiv.ofBijective _ (addIndex_bij h)) (R.name_add i T f)

theorem exposes_none (f : V → Option (Option I)) :
    D.Exposed z ∅ f ↔ R.displays z ∅ f := by
  have b : R.displays z ∅ f ↔ Regular ((D.display z 0).submatrix f f) :=
    relabel _ _ _ noPorts (fun _ => rfl)
  rw [b]
  constructor
  · rintro ⟨t,h,g,p⟩
    have e : t = 0 := funext (fun i => h i (notMem_empty i))
    rwa [e] at p
  · exact fun h => ⟨_,fun _ _ => rfl,D.firm_zero,h⟩

variable [Infinite F]
theorem spread (S : Finset U) (f : V → Option (Option I)) :
    D.Exposed z S f ↔ ∃ T ⊆ S, R.displays z T f := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    rw [R.exposes_none]
    simp
  | @insert i S h ih =>
    rw [R.exposed_insert,ih f,ih (R.addPair i f)]
    constructor
    · rintro (⟨T,p,q⟩|⟨T,p,q⟩)
      · exact ⟨T,p.trans (subset_insert ..),q⟩
      · exact ⟨insert i T,insert_subset_insert i p,
          (R.displays_add z (fun a => h (p a)) f).mpr q⟩
    · rintro ⟨T,p,q⟩
      rcases subset_cases p with a|⟨W,a,rfl⟩
      · exact Or.inl ⟨T,a,q⟩
      · exact Or.inr ⟨W,a,(R.displays_add z (fun b => h (a b)) f).mp q⟩

end NR53.Skew.Hubs
