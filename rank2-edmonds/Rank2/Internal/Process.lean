import Rank2.Internal.Component

/-! One backward scan discovers one vertex per step, regardless of
component sizes. Completed components are named by their first vertex.
The in-progress component keeps the union of its predecessor sets. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

variable {V : Type} {E : V → V → Prop} {S T U Y F : Set V} {r : V → ℕ}
    {x y a : V} {f : V → V}

def donePart (T : Set V) (f : V → V) (x : V) := {y | y ∉ T ∧ f y = f x}

def Ranked (E : V → V → Prop) (f : V → V) (T : Set V) :=
  ∀ x ∉ T, Full E (donePart T f x) ∧ f x ∈ donePart T f x

def Labels (E : V → V → Prop) (f : V → V) :=
  ∀ x, Full E {y | f y = f x} ∧ f (f x) = f x

theorem Ranked.revise [DecidableEq V] (h : Ranked E f T) (hx : x ∈ T) (a : V) :
    Ranked E (Function.update f x a) T := by
  intro y hy
  have he (u) (hu : u ∉ T) : Function.update f x a u = f u :=
    Function.update_of_ne (show u ≠ x from fun e => hu (e.symm ▸ hx)) ..
  have hh : donePart T (Function.update f x a) y = donePart T f y := by
    ext u
    simp only [donePart,Set.mem_ofPred_eq]
    exact and_congr_right (fun hu => by rw [he _ hu,he _ hy])
  rw [hh,he _ hy]
  exact h _ hy

theorem Ranked.extend (h : Ranked E f T) (hy : Y ⊆ T) (ha : a ∈ Y)
    (he : ∀ u ∈ Y, f u = a) (hf : Full E Y) :
    Ranked E f (T \ Y) := by
  intro x hx
  have hh (u) (hu : u ∉ T) : f u ≠ a :=
    fun e => (h u hu).2.1 (e.symm ▸ hy ha)
  by_cases ht : x ∈ T
  · have hyx : x ∈ Y := by by_contra hn; exact hx ⟨ht,hn⟩
    have hfx := he _ hyx
    have he' : donePart (T \ Y) f x = Y := by
      ext u
      constructor
      · intro hu
        by_contra hn
        exact hh u (fun ht => hu.1 ⟨ht,hn⟩) (hu.2.trans hfx)
      · exact fun hu => ⟨fun h' => h'.2 hu,(he _ hu).trans hfx.symm⟩
    rw [he',hfx]
    exact ⟨hf,ha⟩
  have he' : donePart (T \ Y) f x = donePart T f x := by
    ext u
    constructor
    · intro hu
      refine ⟨fun ht' => ?_,hu.2⟩
      have hyu : u ∈ Y := by by_contra hn; exact hu.1 ⟨ht',hn⟩
      exact hh _ ht (hu.2.symm.trans (he _ hyu))
    · exact fun hu => ⟨fun h' => hu.1 h'.1,hu.2⟩
  rw [he']
  exact h _ ht

structure Process (E : V → V → Prop) (r : V → ℕ) (U F : Set V) (a : V) (f : V → V) : Prop where
  evidence : ∃ T Y, Closed E T ∧ U = T \ Y ∧ F = possible E Y ∧ Ranked E f T ∧
    (Y = ∅ ∨ Flood E r T Y a ∧ ∀ u ∈ Y, f u = a)

namespace Process

theorem start (E : V → V → Prop) (r : V → ℕ) (a : V) :
    Process E r Set.univ ∅ a id := by
  refine ⟨Set.univ,∅,fun _ _ _ _ => trivial,by simp,?_,fun _ hx => False.elim (hx trivial),.inl rfl⟩
  ext x; simp [possible]

theorem step [DecidableEq V] (h : Process E r U F a f) (hx : x ∈ U) (hp : x ∈ F) :
    Process E r (U \ {x}) (F ∪ {y | E y x}) a (Function.update f x a) := by
  obtain ⟨T,Y,hT,rfl,rfl,hf,hh⟩ := h.evidence
  rcases hh with rfl|⟨hy,he⟩
  · simp [possible] at hp
  refine ⟨T,insert x Y,hT,?_,?_,hf.revise hx.1 a,.inr ⟨hy.add hx.1 hp,?_⟩⟩
  · ext z
    simp only [Set.mem_sdiff,Set.mem_singleton_iff,Set.mem_insert_iff]
    tauto
  · ext z; simp [possible,or_comm]
  · rintro y (rfl|hy)
    · exact Function.update_self ..
    rw [Function.update_of_ne (show y ≠ x from fun e => hx.2 (e ▸ hy))]
    exact he y hy

theorem close [Finite V] (h : Process E r U F a f) (hr : Sequence E r)
    (hn : ∀ i ∈ U, i ∉ F) : Closed E U ∧ Ranked E f U := by
  obtain ⟨T,Y,hT,rfl,rfl,hf,hh⟩ := h.evidence
  rcases hh with rfl|⟨hy,he⟩
  · simpa using And.intro hT hf
  have hc := hy.outside hn
  exact ⟨hc,hf.extend hy.sub hy.root he (hy.full hc hr)⟩

theorem restart [Finite V] [DecidableEq V] (h : Process E r U F a f)
    (hr : Sequence E r) (hn : ∀ i ∈ U, i ∉ F) (hx : Highest r U x) :
    Process E r (U \ {x}) {y | E y x} x (Function.update f x x) := by
  obtain ⟨hc,hf⟩ := h.close hr hn
  refine ⟨U,{x},hc,rfl,?_,hf.revise hx.1 x,.inr ⟨Flood.start hc hx,?_⟩⟩
  · ext z; simp [possible]
  · rintro y rfl; exact Function.update_self ..

theorem labels [Finite V] (h : Process E r ∅ F a f) (hr : Sequence E r) : Labels E f := by
  obtain ⟨_,hf⟩ := h.close hr (by simp)
  intro x
  have hh := hf x (by simp)
  simpa [donePart] using hh

end Process
end Rank2.Internal.Cut.Scc

