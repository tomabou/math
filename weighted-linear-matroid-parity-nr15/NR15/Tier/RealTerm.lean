import NR15.Tier.Frame
import NR15.Tier.Spin

/-! The O3 columns are values of the exterior-algebra response on
the actual ordered pair word. Any order of its axes can be used. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Set Module NR53.Skew NR53.Wedge NR53.Wedge.Spin

variable {F I J : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : Matrix I I F} {f : I → F}

omit [Fintype I] [DecidableEq I] in
theorem border_sub (A : Matrix I I F) (f : I → F) (e : J → I) :
    (border A f).submatrix (Option.map e) (Option.map e) =
      border (A.submatrix e e) (f ∘ e) := by
  ext (i|i) (j|j) <;> rfl

theorem real_term (a : Alt A) (f : I → F)
    {L : List I} (q : L.Nodup) {e : J → I}
    (legs : ∀ i, i ∈ L ↔ i ∈ Set.range e) :
    Response F (padded (border A f) (Set.range (Option.map e)))
      (NR53.Skew.cons (vac ((matrixForm a).C (term F L)))
        (response (dotProductEquiv F I f) ((matrixForm a).C (term F L)))) := by
  let V := Chosen L.reverse
  let j : V → I := Subtype.val
  have ji : Function.Injective j := Subtype.val_injective
  have r : Set.range (Option.map e) = Set.range (Option.map j) := by
    ext k
    cases k with
    | none => exact iff_of_true ⟨none,rfl⟩ ⟨none,rfl⟩
    | some k =>
      constructor
      · rintro ⟨_|b,h⟩
        · contradiction
        have eq := Option.some.inj h
        exact ⟨some ⟨k,List.mem_reverse.mpr ((legs _).mpr ⟨b,eq⟩)⟩,rfl⟩
      · rintro ⟨_|b,h⟩
        · contradiction
        obtain ⟨l,v⟩ := (legs b.val).mp (List.mem_reverse.mp b.property)
        exact ⟨some l,congrArg some (v.trans (Option.some.inj h))⟩
  have h := principal_kernel (border A f) (Option.map_injective ji)
  rw [border_sub] at h
  have rev : L.reverse.Nodup := List.nodup_reverse.mpr q
  have g := h.transport (spin_response a rev f)
  change Response F (padded _ _) (gather F (Option.map (Subtype.val : Chosen L.reverse → I))
    (oddVector (matrixForm a) L.reverse (dotProductEquiv F I f))) at g
  rw [spin_full _ rev,rootFlip,LinearEquiv.trans_apply,pairing_apply,
    inverse,List.reverse_reverse,from_empty q] at g
  rwa [r]

namespace Builder
open NR53 Ordinary Sum
variable {W : Type} [Fintype W] [DecidableEq W] {x : Input F}
  {K : Matrix (B x) W F} {d : B x ⊕ W → F} {leg : Y x → B x ⊕ W}
open scoped Classical

theorem wanted_term (K : Matrix (B x) W F) (T : Labels x) (good : Legal T leg)
    (mono : MonoTrial (white x) d) {L : List (B x ⊕ W)} (q : L.Nodup)
    (legs : ∀ i, i ∈ L ↔ i ∈ Set.range (leg ∘ indexLeg T)) :
    ∃ t : F, t ≠ 0 ∧ wanted K d leg T = t •
      response (dotProductEquiv F _ d) ((matrixForm (bipartite_alt K)).C (term F L)) := by
  have inj := ((valid_iff (fun h => h)).mp good).1
  let A := border (bipartite K) d
  have h := principal_kernel A (Option.map_injective inj)
  unfold A at h
  rw [border_sub] at h
  obtain ⟨z,zr⟩ := exists_response (F := F) (nullspace
    (border ((bipartite K).submatrix (leg ∘ indexLeg T) (leg ∘ indexLeg T))
      (d ∘ leg ∘ indexLeg T)))
  obtain ⟨t,p,r⟩ := wanted_valid (K := K) T good mono zr
  obtain ⟨u,v,g⟩ := (h.transport zr).ratio (real_term (bipartite_alt K) d q legs)
  exact ⟨t*u,mul_ne_zero p v,by rw [r,g,map_smul,mul_smul];rfl⟩

end Builder
end NR15.Tier
