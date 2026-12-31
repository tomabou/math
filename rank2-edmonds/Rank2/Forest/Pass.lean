import Rank2.Forest.Atlas

/-! From the tests run on the three tables and the checked internal
transfers to the symbolic gap stopping condition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Atlas
open Internal Pencil Transfer

variable {m : ℕ} {K H J I : Type} [Field K] [Fintype H] (F : Atlas m H)

def exteriorTable (C : Mid m K) (b : Right m K) (i : F.Chosen) :=
  let c := F.pieces C b i
  (mask c.supp K - c.input) * C * F.Q C b * (1 - mask c.supp K)

structure Passed (L : Matrix I (Line m) K) (C : Mid m K) (b : Right m K)
    (t : Fin m → K) (good : F.Chosen → Prop) : Prop where
  first : L * F.Q C b = 0
  second : mask F.passive K * C * F.Q C b = 0
  third : ∀ i, good i → F.exteriorTable C b i = 0
  inner : ∀ i : F.Chosen, good i → Vanishes ((F.tree i).predicted C b) C b (F.set i) t

variable {F} {L : Matrix I (Line m) K} {C : Mid m K} {R : Matrix (Line m) J K}
    {b : Right m K} {t : Fin m → K} {good : F.Chosen → Prop}

theorem Valid.certificate (h : F.Valid C b R) (hp : F.Passed L C b t good) :
    Certificate C L R (all m) t (F.pieces C b) good F.passive F.blocked := by
  refine ⟨fun _ _ _ => rfl,h.family.apart,fun _ _ => rfl,h.family.inactive,
    hp.first,?_,h.family.erase,hp.second,?_⟩
  · ext ⟨i,j⟩ c
    rw [mask_mul]
    cases hi : F.passive i
    · rfl
    · exact h.zeroRight i (h.passive i hi) j c
  · intro i hi
    exact canonical_pass ((F.tree i).predicted_support _ _)
      (h.input i).1 (h.input i).2 (h.line i)
      ((h.family.outside_iff C i).mpr (hp.third i hi)) (hp.inner i hi)

variable {n p r d k : ℕ} {a : Data n p m K} {s : Support m}
    {P : Matrix (Fin p) (Fin n) K} [DecidablePred good]

theorem Valid.stops (hp : Elim.Pivot (atPoint a s t) r P)
    (h : F.Valid (mask s K * feedback P (u a) (v a))
      b (mask s K * Compress.right (atPoint a s t) P (v a)))
    (ht : F.Passed (Compress.left (atPoint a s t) P (u a))
      (mask s K * feedback P (u a) (v a)) b t good)
    (hk : 0 < k) (hd : 8*m ≤ k*d)
    (hs : 8 * requests (F.pieces (mask s K * feedback P (u a) (v a)) b) good F.blocked k < d) :
    Pencil.rank a s < r + d := by
  have hc := h.certificate ht
  have hgap := hc.masked_gap hp
  let c := F.pieces (mask s K * feedback P (u a) (v a)) b
  have hbig := large_le (fun i => (c i).supp) hc.apart hk hd
  rw [Fintype.card_subtype] at hgap
  let bad := Finset.univ.filter fun i => ¬good i
  have hcard := Finset.card_filter_add_card_filter_not (s := bad)
    (fun i => count (c i).supp ≤ k)
  have hle : (bad.filter fun i => ¬count (c i).supp ≤ k).card ≤
      (Finset.univ.filter fun i => ¬count (c i).supp ≤ k).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  unfold bad at hcard hle
  rw [Finset.filter_filter] at hcard
  unfold requests at hs
  unfold c at hcard hle hbig
  omega

end Rank2.Forest.Atlas
