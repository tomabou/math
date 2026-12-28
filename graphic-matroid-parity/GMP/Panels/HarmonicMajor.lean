import GMP.Panels.HarmonicLineage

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


theorem major_dummy (aux : OnDummy t x) : ¬h.major x := by
  rcases aux with ⟨e,m,rfl|rfl⟩ <;> obtain ⟨_,_,rfl⟩ := h.dummy m <;> exact id

theorem K0_minor (minor : ¬h.major x) (y : Node n m) : h.K0 x y = 0 := by
  rcases x with _|_|⟨i,b⟩
  · exact (minor trivial).elim
  · exact (minor trivial).elim
  change Physical.bit (Change.baseAt G s) (.inr (.inr (i,b))) y = 0
  apply Physical.zero
  rcases y with ⟨j,d⟩|_|_ <;> simp [Change.baseAt,chartAt,Reverse.fill,Adj]

include h

theorem dummy_known (aux : OnDummy t x) : t.known x = true := by
  rcases aux with ⟨e,me,rfl|rfl⟩
  · obtain ⟨K,c,l,_⟩ := h.guarded.attached _ me
    obtain ⟨i,hi,rfl⟩ := (h.frame.date.range K).mp c
    exact h.member_known hi l
  rcases (h.stamps.dummy e me).2 with busy|⟨_,K,m,_⟩
  · exact busy.2.1
  obtain ⟨i,hi,rfl⟩ := (h.frame.date.range K).mp m.1
  exact h.member_known hi m.2.2.1

theorem minor_tip (me : e ∈ t.dummy) : ¬ h.major e.1 :=
  h.major_dummy ⟨_,me,.inl rfl⟩

theorem reply_nil {i : Node n m} (w : Harmonic.Wave t h.K0 i C) (me : e ∈ t.dummy) :
    Harmonic.face t C e.1 = 0 :=
  (w.image _).trans (h.K0_minor (h.minor_tip me) _)

theorem tip_neighbor (me : e ∈ t.dummy) (hit : Adj t.A e.1 x) :
    t.known x = true := by
  obtain ⟨K,c,l,_⟩ := h.guarded.attached _ me
  obtain ⟨i,hi,rfl⟩ := (h.frame.date.range K).mp c
  rcases h.walls.fence _ (h.frame.date.member hi) _ me l x hit with m|rfl
  · exact h.member_known hi m
  exact h.dummy_known ⟨_,me,.inr rfl⟩

end GMP.Panels.FrozenChart
