import FastLDMI.Expose.Product

/-!
# Filtering the crossing vertex of an odd part

The zero-test uses perfect matchings only on the support graph of
the actual matrix. The cancellations among those matchings are preserved.
-/
open LDMI Finset
namespace FastLDMI.Pf
noncomputable section
open scoped Classical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Mat V K} {s t u : Finset V} {x y : V} {m : V → V}

/-- Linear test on masked Pfaffians. -/
theorem witness_match {ι : Type} (a : Alt A) (qs : Finset ι) (F : ι → Cuts V) (u : ι → K)
    (h : ∑ q ∈ qs, u q * pf (masked A (F q)) s ≠ 0) :
    ∃ m, Match (Edge A) s m ∧ (∑ q ∈ qs, if compatible (F q) m s then u q else 0) ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      simp only [expand_mask a _ hx, mul_sum, ← mul_assoc] at h
      rw [sum_comm] at h
      obtain ⟨y,hy,hn⟩ := exists_ne_zero_of_sum_ne_zero h
      let t := (s.erase x).erase y
      let c := A x y * sign K s x * sign K (s.erase x) y
      let v := fun q => u q * (if same (F q) x y then c else 0)
      have hne : y ≠ x := (mem_erase.mp hy).1
      have ex : x ∉ t := by simp [t]
      have ey : y ∉ t := by simp [t]
      have ed : t ⊂ s := Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hx)
      have nz : Edge A x y := by
        intro bad
        apply hn
        refine sum_eq_zero fun q _ => ?_
        simp [bad]
      obtain ⟨m,hm,he⟩ := ih t ed v hn
      have eq : insert x (insert y t) = s := by ext; unfold t; grind
      refine ⟨link x y m, eq ▸ hm.link ex ey hne.symm nz (a.flip nz), ?_⟩
      rw [← eq]
      intro hz
      apply he
      refine Eq.trans ?_ (show (∑ q ∈ qs, if compatible (F q) (link x y m)
        (insert x (insert y t)) then u q else 0) * c = 0 from by rw [hz,zero_mul])
      rw [sum_mul]
      refine sum_congr rfl fun q _ => ?_
      rw [compatible_link ex ey]
      by_cases b : same (F q) x y <;> by_cases d : compatible (F q) m t <;> simp [b,d,v]
    · rw [not_nonempty_iff_eq_empty.mp hs] at h ⊢
      exact ⟨id,Match.empty _ id,by simpa [compatible] using h⟩


omit [Fintype V] in
theorem compatible_cut (h : Paired m s) (sub : t ⊆ s) (_hx : x ∈ t)
    (thin : (ports t m).card = 1) :
    compatible {t.erase x} m s ↔ x ∈ ports t m := by
  obtain ⟨y,eq⟩ := card_eq_one.mp thin
  have py : y ∈ ports t m := by simp [eq]
  obtain ⟨hy,out⟩ := (h.port_iff sub).mp py
  constructor
  · intro c
    by_cases he : y = x
    · exact he ▸ py
    have f := (c y (sub hy) (t.erase x) (by simp)).mp (mem_erase.mpr ⟨he,hy⟩)
    exact (out (mem_of_mem_erase f)).elim
  · rw [eq,mem_singleton]
    rintro rfl
    have a := h.inner sub
    rw [eq,sdiff_singleton_eq_erase] at a
    intro i hi v hv
    rw [mem_singleton.mp hv]
    exact ⟨fun e => a.mem e,fun e => by simpa [h.inv hi] using a.mem e⟩

/-- Assign each nonzero term to its unique port. -/
theorem port_split (a : Alt A) (sub : t ⊆ s)
    (thin : ∀ m, Match (Edge A) s m → (ports t m).card = 1) :
    pf A s = ∑ x ∈ t, pf (masked A {t.erase x}) s := by
  let L := insert none (t.image (some : V → Option V))
  let F : Option V → Cuts V := fun z => Option.elim z ∅ (fun x => {t.erase x})
  let u : Option V → K := fun z => Option.elim z 1 (fun _ => -1)
  have sumL (f : Option V → K) :
      (∑ b ∈ L, f b) = f none + ∑ x ∈ t, f (some x) := by
    unfold L; rw [sum_insert (by simp),sum_image (by simp [Set.InjOn])]
  by_contra ne
  have nz : ∑ b ∈ L, u b * pf (masked A (F b)) s ≠ 0 := by
    rw [sumL]
    simpa [F,u,sub_eq_add_neg] using sub_ne_zero.mpr ne
  obtain ⟨m,hm,nonzero⟩ := witness_match a L F u nz
  apply nonzero
  rw [sumL]
  have c := thin m hm
  have e : (∑ x ∈ t, if compatible (F (some x)) m s then u (some x) else 0) =
           ∑ x ∈ ports t m, (-1 : K) := by
    rw [show ports t m = t.filter (fun x => x ∈ ports t m) by ext; grind, sum_filter]
    refine sum_congr rfl fun x hx => ?_
    change (if compatible {t.erase x} m s then (-1 : K) else 0) = _
    rw [compatible_cut hm.toPaired sub hx c]
    by_cases e : x ∈ ports t m <;> simp [e]
  rw [e,sum_const,c]
  simp [F,u,compatible,same]

end
end FastLDMI.Pf
