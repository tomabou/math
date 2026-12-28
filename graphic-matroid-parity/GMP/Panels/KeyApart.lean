import GMP.Panels.KeyBlock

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

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


theorem separate_real (valid : h.major x) (outside : ∀ i, h.Outer i → x ∉ h.members i)
    (opp : (config G.matrix s).base x ≠ (config G.matrix s).base y)
    (same : t.block x = t.block y) : x = y := by
  by_contra ne
  obtain ⟨H,cut,b,_,_,mx,my⟩ := h.facts.blocks.pair x y opp same
  obtain ⟨i,hi,sub⟩ := h.raw_outer cut
  rcases mx with l|e
  · exact outside i hi (sub l)
  rcases my with r|f
  · have m := ((h.mem_top hi).mp (sub r)).1
    have bud := ((h.in_block hi).mp (same.trans m)).resolve_left (outside i hi)
    exact h.major_dummy ⟨_,(h.split hi.1.1).1,.inr bud⟩ valid
  exact ne (e.trans f.symm)

theorem direct_apart (p : h.Loose) (off : p.val ∉ B.proposal) (my : y ∈ B.U) (b : Bool)
    (opp : (config G.matrix s).base (.inl (p.val,b)) ≠ (config G.matrix s).base y) :
    t.block (.inl (p.val,b)) ≠ t.block y := by
  intro same
  have eq := separate_real (h := h) (x := .inl (p.val,b)) trivial
    (fun i hi => h.outside_pair p hi b) opp same
  subst y
  rcases mem_union.mp my with q|d
  · exact off (h.original_real.mp q)
  obtain ⟨_,_,eq⟩ := mem_image.mp d
  cases eq

theorem free_apart (z : Fin n) (free : z ∈ B.free) (my : y ∈ B.U)
    (opp : (config G.matrix s).base (unitRow m (2*m+n) z) ≠ (config G.matrix s).base y) :
    t.block (unitRow m (2*m+n) z) ≠ t.block y := by
  intro same
  have eq := separate_real (h := h) (x := unitRow m (2*m+n) z) trivial
    (fun _ hi => h.outside_source hi z) opp same
  subst y
  rcases mem_union.mp my with q|d
  · obtain ⟨_,_,_,eq⟩ := h.original_iff.mp q
    cases eq
  obtain ⟨i,mi,eq⟩ := mem_image.mp d
  obtain rfl : i = z := by simpa [unitRow] using eq
  exact (mem_sdiff.mp free).2 mi


end Bag
end GMP.Panels.FrozenChart
