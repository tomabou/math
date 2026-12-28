import GMP.Panels.PortBlocks

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

theorem scope_live (mem : x ∈ h.scope Q D v) (hi : h.Outer i)
    (eq : t.block x = h.bud i) : h.used Q i := by
  rcases (h.in_block hi).mp eq with mx|rfl
  · obtain ⟨J,g,rfl,_⟩ := h.scope_belongs mem hi mx
    exact (h.peak_used J).mp g
  · obtain ⟨J,g,rfl,_⟩ := h.scope_bud mem hi
    exact (h.peak_used J).mp g

theorem scope_sub (mem : x ∈ h.scope Q D v) : x ∈ h.activeSpace D Q := by
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · rcases v with ⟨J|p,g⟩|⟨J|p,g⟩|z
    · exact mem_union_left _ (h.surface_dummy ⟨_,(h.split (h.peak J).1.1).1,
        .inr (mem_singleton.mp mem)⟩)
    · obtain rfl : x = .inl (p.val,false) := mem_singleton.mp mem
      exact mem_union_left _ (h.surface_real.mpr ((h.loose_used p).mp g))
    · exact mem_union_left _ (mem_inter.mp mem).2
    · obtain rfl : x = .inl (p.val,true) := mem_singleton.mp mem
      exact mem_union_left _ (h.surface_real.mpr ((h.loose_used p).mp g))
    · obtain rfl : x = unitRow _ _ z.val := mem_singleton.mp mem
      exact mem_union_right _ (mem_image_of_mem _ z.property)
  · intro bad
    obtain ⟨_,i,hi,no,eq⟩ := h.mem_idle.mp bad
    exact no (h.scope_live mem hi eq)

theorem scope_full (sub : D ⊆ h.roots) (x : Node n m) :
    x ∈ h.activeSpace D Q ↔ ∃ v, x ∈ h.scope Q D v := by
  refine ⟨?_,fun ⟨_,a⟩ => h.scope_sub a⟩
  intro v
  obtain ⟨mx,on⟩ := mem_sdiff.mp v
  by_cases shell : ∃ i, h.Outer i ∧ t.block x = h.bud i
  · obtain ⟨i,hi,eq⟩ := shell
    let J : h.Peak := ⟨i,h.peak_iff.mpr hi⟩
    have busy : h.used Q i := of_not_not (fun off =>
      on (h.mem_idle.mpr ⟨h.idle_dummy hi off sub mx eq,i,hi,off,eq⟩))
    let g := (h.peak_used J).mpr busy
    rcases (h.in_block hi).mp eq with z|rfl
    · refine ⟨.inr (.inl ⟨.inl J,g⟩),?_⟩
      change x ∈ h.zone i Q
      rw [h.zone_eq hi.1.1 sub]
      exact mem_inter.mpr ⟨z,mx⟩
    · exact ⟨.inl ⟨.inl J,g⟩,mem_singleton_self _⟩
  rcases mem_union.mp mx with real|single
  · rcases h.surface_iff.mp real with ⟨p,m,b,rfl⟩|⟨e,me,eq⟩
    · have bare : p ∈ h.loose := by
        rw [h.loose_iff]
        rintro ⟨i,hi,m⟩
        exact shell ⟨i,hi,((h.mem_top hi).mp ((h.mem_pair hi p b).mp m)).1⟩
      let P : h.Loose := ⟨p,bare⟩
      let g := (h.loose_used P).mpr m
      cases b
      · exact ⟨.inl ⟨.inr P,g⟩,mem_singleton_self _⟩
      · exact ⟨.inr (.inl ⟨.inr P,g⟩),mem_singleton_self _⟩
    · obtain ⟨i,hi,a,b⟩ := h.carved me
      rcases eq with rfl|rfl
      · exact (shell ⟨i,hi,a⟩).elim
      · exact (shell ⟨i,hi,b⟩).elim
  · obtain ⟨z,m,rfl⟩ := mem_image.mp single
    exact ⟨.inr (.inr ⟨z,m⟩),mem_singleton_self _⟩

end GMP.Panels.FrozenChart
