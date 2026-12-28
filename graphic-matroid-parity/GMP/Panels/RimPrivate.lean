import GMP.Panels.RimNow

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

variable {v w : B.Rim}


theorem next_hit (gt : 1 < j) (nz : h.plate (h.inlet g j) (B.endpoint v) ≠ 0) :
    ∃ l : 0 < h.lengths B.proposal g,
      j - 1 = B.count g ∧ v = .inr (.inl ⟨g,l⟩) := by
  obtain ⟨_,eq⟩ := h.input_link gt nz
  rcases v with _|⟨u,l⟩|_ <;> try cases eq
  simp only [endpoint,outlet,Option.some.injEq,inr.injEq,inl.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,e,_⟩ := eq
  exact ⟨l,by rw [← B.length_count]; omega,rfl⟩

theorem future_load (gt : 1 < j) (J : h.Peak) :
    B.load (h.inlet (.inl J) j) = B.pin J (j-1) := by
  let z := h.inlet (.inl J) j
  have e : h.ordinarySignal z = 0 := by
    simp [z,ordinarySignal,inlet,future,UMP.Shell.Chain.later,show j-1 ≠ 0 by omega]
  have no : h.audible z = 0 := by funext x; simp [audible,e]
  unfold load
  rw [no,zero_add]
  rfl

theorem future_port (issued : h.present (.inl J) j) (gt : 1 < j) (v : B.Rim) :
    ∑ x, B.portRow v x * B.load (h.inlet (.inl J) j) x =
      h.plate (h.inlet (.inl J) j) (B.endpoint v) := by
  rw [B.future_load gt]
  by_cases eq : j-1 = B.count (.inl J)
  · have busy : 0 < B.count (.inl J) := by omega
    have l : 0 < h.lengths B.proposal (.inl J) := (B.length_count _).symm ▸ busy
    have s : ∑ x, B.portRow v x * B.pin J (j-1) x = B.portRow v (B.anchor J busy) := by
      simp [pin,busy,eq,atom]
    rw [s,B.row_anchor J busy l]
    split
    · next e =>
      subst v
      rw [endpoint,B.length_count,← eq,h.input_one issued gt]
    next off =>
      symm
      by_contra nz
      obtain ⟨_,_,e⟩ := B.next_hit gt nz
      exact off e
  have zero : h.plate (h.inlet (.inl J) j) (B.endpoint v) = 0 := by
    by_contra nz
    obtain ⟨_,e,_⟩ := B.next_hit gt nz
    exact eq e
  simp [pin,eq,zero]


end Bag
end GMP.Panels.FrozenChart
