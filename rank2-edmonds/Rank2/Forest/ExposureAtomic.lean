import Rank2.Forest.ExposureMap

/-! To rule out a new split, take one old edge across it and
reverse the shift using that edge as the pivot. Extending the
field does not introduce any new zero remainder. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


variable {k : Fin m} {z : L} {f : K →+* L} {T : Mid m L}

theorem reflect_across
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hl' : Local (moveL (C.map f) T (a.map f)) (advance (C.map f) T)
          (moveR (C.map f) T (b.map f)) (Support.all m))
    (ha' : Active (moveL (C.map f) T (a.map f)) (moveR (C.map f) T (b.map f)) (Support.all m))
    (hr : Resolves (C.map f) (scales (spike k z)) T) (hz : a.map f*T*b.map f = 0)
    (X Y : Set (Fin m)) (hk : k ∈ X ∨ k ∈ Y)
    (he : (system hl ha).edge x r) (he' : (system hl' ha').edge x r)
    (h : (system hl' ha').Across x r X Y) :
    (system hl ha).Across x r X Y := by
  have ho := reverse hr hz
  have hp := pivot hl ha he
  have hq := pivot hl ha ((system hl ha).symm he)
  have hp' := pivot hl' ha' he'
  have hq' := pivot hl' ha' ((system hl' ha').symm he')
  intro u hu t ht
  rw [fits_iff hl ha he,← hp.transmit f,← hq.transmit f]
  obtain ⟨ha₁,ha₂⟩ := (fits_iff hl' ha' he').mp (h u hu t ht)
  rcases hk with hk|hk
  · obtain ⟨h₁,h₂⟩ := (fits_iff hl' ha' he').mp (h k hk t ht)
    exact ⟨ho.row hp' (hp.map f) ha₁ h₁,ho.col hq' (hq.map f) ha₂ h₂⟩
  · obtain ⟨h₁,h₂⟩ := (fits_iff hl' ha' he').mp (h u hu k hk)
    exact ⟨ho.col hp' (hp.map f) ha₁ h₁,ho.row hq' (hq.map f) ha₂ h₂⟩

theorem preserve : Preserve := by
  intro m K L _ _ k z a b C T f hl ha hp hn hr hz hl' ha' hw X hX h
  by_cases hx : X.Nonempty
  · by_cases hy : (Set.univ \ X).Nonempty
    · obtain ⟨i,hi,j,hj,he⟩ := hn X hX hx hy
      have he' := (edge_iff hl' ha').mpr (hw i j ((edge_iff hl ha).mp he))
      have hh : k ∈ X ∨ k ∈ Set.univ \ X :=
        (em (k ∈ X)).imp_right fun h => ⟨Set.mem_univ _,h⟩
      exact hp X hX ((reflect_across hl ha hl' ha' hr hz _ _ hh he he'
        (h _ hi _ hj he')).between he)
    · exact Or.inr (by intro i hi; exact (hy ⟨i,hi⟩).elim)
  · exact Or.inl (by intro i hi;exact (hx ⟨i,hi⟩).elim)

end Rank2.Expose

