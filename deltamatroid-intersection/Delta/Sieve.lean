module

public import Delta.Probe

/-! Uniformly enumerated constants and an exhaustive monic search. The
tie-breaking order is fixed before labels are sampled. -/
@[expose] public section

namespace Delta
namespace Seed
open Matrix Finset Function View SplitField
noncomputable section

variable {F W K I : Type*} [Field F] [Field K] {Γ Δ : View W F}
    {l m p Q : ℕ}

def Numbers (Γ : View W F) (Q : ℕ) := ∀ i : Fin Q, Γ.Has fun _ => (i.val : F)

theorem Numbers.mono (h : Numbers Γ Q) (d : Γ ≤ Δ) : Numbers Δ Q := fun i => (h i).mono d

theorem numbers (Γ : View W F) (Q : ℕ) : Plan raw Γ (Q*Q) fun Δ => Numbers Δ Q := by
  have h := Plan.uniform (P := fun i : Fin Q => fun Δ => Δ.Has fun _ => (i.val : F))
    (fun _ _ _ d z => z.mono d) fun i => (literal (r := raw) (Γ := Γ) i.val).weaken i.isLt.le
  rwa [Fintype.card_fin] at h

variable [Fintype I]

open scoped Classical in
def first (P : I → Prop) [Nonempty I] : I :=
  let s := univ.filter P
  if h : s.Nonempty then (exists_min_image s (Fintype.equivFin I) h).choose else Classical.arbitrary I

theorem first_valid {P : I → Prop} [Nonempty I] (h : ∃ i, P i) : P (first P) := by
  classical
  have hs : (univ.filter P).Nonempty := by simpa [Finset.Nonempty] using h
  unfold first
  simp only [hs,↓reduceDIte]
  exact (mem_filter.mp (exists_min_image _ _ hs).choose_spec.1).2

theorem scan [Nonempty I] {A : I → W → Sq F l} (ha : ∀ i, Γ.Mat (A i))
    (hp : 0 < p) (hm : p^l ≤ 2^m) :
    BuildMat raw Γ (Fintype.card I * (l*(50*box l*(m+1))))
      fun w => A (first (fun i => Pass l p (A i w))) w := by
  have u := Plan.uniform (P := fun i Δ => Knows Δ (fun w => Pass l p (A i w)))
    (fun _ _ _ d h => h.mono d) fun i => candidate_test (ha i) hp hm
  refine u.post ?_
  intro Δ d z i j
  let ok := fun a => ∀ w, Δ.live w → Pass l p (A a w)
  refine ((ha (first ok) i j).mono d).congr ?_
  intro w hw
  have h : ok = (fun a => Pass l p (A a w)) := by
    ext a
    exact ⟨fun g => g w hw,fun h => (z a).resolve_right fun f => f w hw h⟩
  rw [h]

variable [Fact p.Prime] (ι : ZMod p →+* F)

theorem Numbers.prime (h : Numbers Γ Q) (hp : p ≤ Q) (a : ZMod p) :
    Γ.Has fun _ => ι a := by
  refine (h ⟨a.val,(ZMod.val_lt a).trans_le hp⟩).congr ?_
  intro _ _
  change (a.val : F) = ι a
  rw [← map_natCast ι,ZMod.natCast_zmod_val]

theorem Numbers.matrix (h : Numbers Γ Q) (hp : p ≤ Q) (a : Fin l → ZMod p) :
    Γ.Mat fun _ => companion ι a := by
  intro i j
  simp only [companion,of_apply]
  by_cases hj : j.val+1 < l
  · simp only [hj,↓reduceDIte]
    exact Γ.unit _ _
  · simp only [hj,↓reduceDIte]
    exact h.prime ι hp _

def selected (p l : ℕ) [Fact p.Prime] :=
  first (fun a : Fin l → ZMod p => Irreducible (poly a))

theorem selected_irred (p : ℕ) [Fact p.Prime] (hl : 0 < l) :
    Irreducible (poly (selected p l)) :=
  first_valid (P := fun a : Fin l → ZMod p => Irreducible (poly a)) (exists_good p hl)

theorem search (h : Numbers Γ Q) (hp : p ≤ Q) (hl : 0 < l) (hm : p^l ≤ 2^m) :
    BuildMat raw Γ (p^l * (l*(50*box l*(m+1)))) fun _ => companion ι (selected p l) := by
  let f := algebraMap F (AlgebraicClosure F)
  have he : (fun a : Fin l → ZMod p => Pass l p (companion ι a)) =
      (fun a => Irreducible (poly a)) := by
    ext a
    simpa only [Nat.card_zmod] using test_iff ι f hl a
  have z := scan (A := fun a _ => companion ι a)
    (fun a : Fin l → ZMod p => h.matrix ι hp a) (Fact.out (p := p.Prime) : p.Prime).pos hm
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,he] at z
  exact z

end
end Seed
end Delta
