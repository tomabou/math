import Rank2.Internal.Climb

/-! Existence of a useful arc in each tour step. A selected arc
either gives the new edge immediately, or permits a single jump. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m n : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {V S : Set (Fin m)} {l p q x y z t : Fin m} {u : Bool}
    {a b f : Fin m → Fin m}

def Entry (W : Cells m K) (u : Bool) (x y t : Fin m) :=
  Color W u x t ∨ Color W u y t ∨ ¬Identical W x y t

def Proposal (W : Cells m K) (u : Bool) (S : Set (Fin m)) (t : Fin m)
    (direct : Bool) (x y : Fin m) :=
  x ∈ S ∧ y ∈ S ∧ (if direct then Color W u x t else
    Color W u x y ∧ ¬Color W u x t ∧ ¬Color W u y t ∧ ¬Identical W x y t)

theorem Climb.pick (h : Climb W u p q b f l.val)
    (ht : Tour (points W p) (V \ {p}) q a b) :
    ∃ e : Arc l.val, Entry W u (start p f l.isLt.le e) (stop q b l.isLt.le e) (b l) := by
  by_contra! hn
  have ha (e : Arc l.val) :
      ¬Color W u (start p f l.isLt.le e) (b l) ∧
      Identical W (start p f l.isLt.le e) (stop q b l.isLt.le e) (b l) :=
    ⟨fun he => hn e (.inl he),by_contra fun he => hn e (.inr (.inr he))⟩
  obtain ⟨hx,_,he⟩ := ht.1.2 l l.isLt
  rcases he with he|he
  · rw [he] at hx
    rcases hx with he|⟨i,hi,hg⟩
    · exact (ha none).1 (he.symm ▸ h.1)
    · have hp : Color W u (f i) (b l) := by rw [← hg]; exact (h.2 i hi).2
      exact (ha (some ⟨i.val,hi⟩)).1 hp
  · apply he
    have all (n) (hh : n ≤ l.val) :
        ∀ i ∈ terrain p q b n, Identical W p i (b l) := by
      induction n with
      | zero =>
        rw [terrain,seen_zero]
        rintro i (rfl|hg)
        · exact identical_refl _ _ _
        rw [Set.mem_singleton_iff.mp hg]
        exact (ha none).2
      | succ n ih =>
        rintro i (hi|hi|⟨j,hj,rfl⟩)
        · exact ih (by omega) i (.inl hi)
        · exact ih (by omega) i (.inr (.inl hi))
        have hv := hj.trans_le hh
        have ht := terrain_sub p q b (by omega : j.val ≤ n) (h.2 j hv).1
        exact (ih (by omega) (f j) ht).trans (ha (some ⟨j.val,hv⟩)).2
    exact all _ le_rfl _ (.inr hx)

theorem Entry.proposal (h : Entry W u x y t) (hx : x ∈ S) (hy : y ∈ S)
    (hc : Color W u x y) :
    (Color W u x t → Proposal W u S t true x y) ∧
    (Color W u y t → Proposal W u S t true y x) ∧
    (¬ Color W u x t → ¬ Color W u y t → Proposal W u S t false x y) :=
  ⟨fun ht => ⟨hx,hy,ht⟩,fun ht => ⟨hy,hx,ht⟩,fun ha hb =>
    ⟨hx,hy,hc,ha,hb,(h.resolve_left ha).resolve_left hb⟩⟩

theorem Retain.both {i j p q : Fin m}
    (h : Retain W Z i j p q) (h' : Retain W Z j i q p) (hc : Color W u i j) :
    Color Z u i j := by
  cases u
  · exact fun he => hc (h.reverse he)
  · exact fun he => hc ⟨h.pure he.1,h'.pure he.2⟩

theorem Retain.points {v : Fin m}
    (h : Retain W Z v y x y) (g : Retain W Z y v y x) (he : Star.points W v x y) :
    Star.points Z v x y := fun hh => he ⟨h.same hh.1,g.same hh.2⟩

end Rank2.Internal.Star
