import FastLDMI.Ibis.Rules

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]


namespace Rules

theorem hush_iff : Hush (act x) Z ↔ x ∈ LinearMap.ker (transform Z) := by
  rw [LinearMap.mem_ker,funext_iff]
  constructor
  · exact fun e i => e _ (List.get_mem _ _)
  intro c e m
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
  exact c j

include w g₀

theorem kernel : LinearMap.ker (transform L.entries) = Submodule.span K {f} := by
  ext x
  rw [← hush_iff,Submodule.mem_span_singleton]
  constructor
  · intro b
    obtain ⟨r,e⟩ := w.spans x (g₀.silent _ b)
    exact ⟨r,e.symm⟩
  rintro ⟨r,rfl⟩
  intro e m
  rw [act_smul,orth (g₀:=g₀) _ m,smul_zero]

theorem length : L.entries.length + 1 = Fintype.card U := by
  have v := (transform L.entries).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto g₀.useful),finrank_top,Module.finrank_pi,Fintype.card_fin,
    kernel (w:=w) (g₀:=g₀),finrank_span_singleton w.source,Module.finrank_pi] at v
  exact v

end Rules

end
end FastLDMI.Ibis
