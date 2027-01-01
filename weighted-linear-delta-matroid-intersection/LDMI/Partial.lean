import LDMI.Metric

/-! Restrict a partial matching by leaving its partner map unchanged.
A partner outside the restriction and a fixed point both mean a hole.
This convention makes a second restriction exactly an intersection. -/

open Finset
namespace LDMI

variable {V K W : Type*} [DecidableEq V]
  {x y : V} {s t u : Finset V} {m n : V → V} {G D : V → V → Prop}

structure PartialM (G : V → V → Prop) (s : Finset V) (m : V → V) : Prop where
  edge : ∀ i ∈ s, m i ∈ s → m i ≠ i → G i (m i)
  inv : ∀ i ∈ s, m i ∈ s → m i ≠ i → m (m i) = i

omit [DecidableEq V] in
theorem Match.partialM (h : Match G s m) : PartialM G s m :=
  ⟨fun _ hi _ _ => h.edge hi, fun _ hi _ _ => h.inv hi⟩

omit [DecidableEq V] in
theorem PartialM.restrict (h : PartialM G s m) (sub : t ⊆ s) : PartialM G t m :=
  ⟨fun i hi hj => h.edge i (sub hi) (sub hj), fun i hi hj => h.inv i (sub hi) (sub hj)⟩

omit [DecidableEq V] in
theorem PartialM.mono (h : PartialM G s m) (e : ∀ i ∈ s, ∀ j ∈ s, G i j → D i j) :
    PartialM D s m := ⟨fun i hi hj ne => e i hi _ hj (h.edge i hi hj ne), h.inv⟩

theorem PartialM.nonport (h : PartialM G s m) (hx : x ∈ s) (hn : x ∉ ports s m) :
    m x ∈ s ∧ m x ≠ x ∧ m (m x) = x ∧ G x (m x) ∧ m x ∉ ports s m := by
  have ht : m x ∈ s := by grind
  have ne : m x ≠ x := by grind
  have inv := h.inv _ hx ht ne
  exact ⟨ht,ne,inv,h.edge _ hx ht ne,by grind⟩

theorem PartialM.interior (h : PartialM G s m) : Match G (s \ ports s m) m := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;> intro i hi <;>
    obtain ⟨hi,he⟩ := mem_sdiff.mp hi <;>
    obtain ⟨hs,hn,hm,hg,hp⟩ := h.nonport hi he
  · exact mem_sdiff.mpr ⟨hs,hp⟩
  · exact hm
  · exact hn
  · exact hg

theorem PartialM.closed (h : PartialM G s m) (e : ports s m = ∅) : Match G s m := by
  simpa [e] using h.interior

theorem PartialM.single (h : PartialM G s m) (e : ports s m = {x}) :
    Match G (s.erase x) m := by
  simpa [e,sdiff_singleton_eq_erase] using h.interior

theorem PartialM.parity (h : PartialM G s m) :
    (ports s m).card % 2 = s.card % 2 := by
  have e := h.interior.toPaired.even
  rw [card_sdiff_of_subset ports_subset] at e
  have hc : (ports s m).card ≤ s.card := card_le_card ports_subset
  omega

theorem port_mono (h : t ⊆ s) (hi : x ∈ t) (hp : x ∈ ports s m) : x ∈ ports t m := by grind

theorem ports_eq (h : ∀ i ∈ s, m i = n i) : ports s m = ports s n := by ext; grind

theorem no_ports (p : Paired m s) : ports s m = ∅ := by
  ext i
  simp only [p.port_iff (Subset.refl _),notMem_empty,iff_false]
  exact fun e => e.2 (p.mem e.1)

theorem one_port (p : Paired m (s.erase x)) (hp : x ∈ ports s m) :
    ports s m = {x} := by
  ext i
  by_cases e : i = x
  · subst i; simp [hp]
  by_cases h : i ∈ s
  · have hn := p.ne (mem_erase.mpr ⟨e,h⟩)
    have ht := (mem_erase.mp (p.mem (mem_erase.mpr ⟨e,h⟩))).2
    simp [e,hn,ht]
  · simp [e,h]

theorem port_unique (e : (ports s m).card ≤ 1) (hx : x ∈ ports s m) :
    ports s m = {x} := by
  ext i; rw [mem_singleton]; exact ⟨fun h => card_le_one.mp e i h x hx, fun g => g.symm ▸ hx⟩

theorem ports_extend
    (e : ∀ i ∈ t, i ≠ x → m i = n i)
    (hm : x ∈ t → x ∈ ports t m) (hn : x ∈ t → x ∈ ports t n) :
    ports t m = ports t n := by
  ext i; by_cases eq : i = x
  · subst i; by_cases hi : x ∈ t
    · exact iff_of_true (hm hi) (hn hi)
    · simp [hi]
  · grind

theorem PartialM.sep (h : PartialM G s m) (ht : t ⊆ s) (hv : Paired m t)
    (hi : x ∈ s \ t) : m x ∉ t := by
  intro he
  have hx := mem_sdiff.mp hi
  have hn : m x ≠ x := by grind
  exact hx.2 (h.inv x hx.1 (ht he) hn ▸ hv.mem he)

theorem PartialM.minus (h : PartialM G s m) (ht : t ⊆ s) (hv : Paired m t) :
    ports (s \ t) m = ports s m := by
  ext i
  have := h.sep ht hv (x := i)
  by_cases hi : i ∈ t
  · have hm := ht (hv.mem hi)
    simp [hi,hm,hv.ne hi]
  · grind

variable [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {A B : Mat V K} {d g : Dual V W} {J P : Finset V}
set_option linter.unusedSectionVars false

/-- Admissibility in a specified collection of cuts. -/
structure Legal (d : Dual V W) (A : Mat V K) (J P : Finset V) (m : V → V) : Prop where
  partialM : PartialM (d.Tight A) P m
  cap : ∀ h ∈ J, 0 < d.q h → (ports (P ∩ d.inside h) m).card ≤ 1

theorem Dual.TM.legal (h : d.TM A P m) : Legal d A d.cuts P m :=
  ⟨h.1.partialM,h.2⟩

theorem Legal.transport (h : Legal g B t P m)
    (edges : ∀ i ∈ P, ∀ j ∈ P, g.Tight B i j → d.Tight A i j)
    (sub : J ⊆ t) (inside : ∀ k ∈ J, d.inside k = g.inside k)
    (price : ∀ k ∈ J, 0 < d.q k → 0 < g.q k) : Legal d A J P m := by
  refine ⟨h.partialM.mono edges, ?_⟩
  intro k hk hp
  rw [inside k hk]
  exact h.cap k (sub hk) (price k hk hp)

end LDMI
