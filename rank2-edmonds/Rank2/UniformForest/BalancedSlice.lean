import Rank2.Forest.BalancedVault
import Rank2.UniformForest.Stream

/-! A bounded slice of an addressable heterogeneous list. Offsets and
sizes are machine words. Partitioning never builds a chain of maps. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

structure Layout (view : R → I) (l : List I) where
  stream : Queue.Stream R
  slot : R → ℕ
  exact : ∀ i, slot (stream.get i) = i.val
  respect : ∀ i j, view i = view j → slot i = slot j
  listed : stream.items.map view = l

structure Slice (view : R → I) (l : List I) where
  stream : Queue.Stream R
  slot : R → ℕ
  exact : ∀ i, slot (stream.get i) = i.val
  respect : ∀ i j, view i = view j → slot i = slot j
  off : ℕ
  size : ℕ
  length : size = l.length
  bound : off+size ≤ stream.size
  value : ∀ i (hi : i < size),
    view (stream.get ⟨off+i,by omega⟩) = l[i]'(by omega)

namespace Slice

@[macro_inline] def full (d : Layout view l) : Slice view l where
  stream := d.stream
  slot := d.slot
  exact := d.exact
  respect := d.respect
  off := 0
  size := d.stream.size
  length := (show d.stream.size=(d.stream.items.map view).length by simp [Queue.Stream.items]).trans (congrArg List.length d.listed)
  bound := by omega
  value := by
    intro i hi
    rcases d with ⟨s,t,h₁,h₂,rfl⟩
    simp [Queue.Stream.items]

@[macro_inline] def front (s : Slice view l) : Slice view (earlier l) where
  stream := s.stream
  slot := s.slot
  exact := s.exact
  respect := s.respect
  off := s.off
  size := s.size/2
  length := by simp only [earlier,List.length_take,cut,s.length];omega
  bound := by have := s.bound;omega
  value := by
    intro i hi
    rw [List.getElem_take]
    exact s.value i (by omega)

@[macro_inline] def back (s : Slice view l) : Slice view (later l) where
  stream := s.stream
  slot := s.slot
  exact := s.exact
  respect := s.respect
  off := s.off+s.size/2
  size := s.size-s.size/2
  length := by rw [later,List.length_drop,cut,s.length]
  bound := by have := s.bound;omega
  value := by
    intro i hi
    rw [List.getElem_drop]
    have ht : cut l+i < s.size := by unfold cut;have := s.length;omega
    rw [← s.value _ ht]
    exact congrArg (fun j => view (s.stream.get j)) (Fin.ext
      (show s.off+s.size/2+i=s.off+(cut l+i) by rw [Nat.add_assoc,cut,s.length]))

theorem range (s : Slice view l) {r : R} (h : view r ∈ l) :
    s.off ≤ s.slot r ∧ s.slot r < s.off+s.size := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem h
  have hh : i < s.size := by rwa [s.length]
  have ht := s.respect _ r ((s.value i hh).trans he)
  rw [s.exact] at ht
  dsimp at ht
  omega

theorem front_iff (s : Slice view l) {r : R} (hr : view r ∈ l) :
    view r ∈ earlier l ↔ s.slot r < s.off+s.size/2 := by
  refine ⟨fun h => (s.front.range h).2,fun h => ?_⟩
  by_contra ht
  exact h.not_ge (s.back.range (rest hr ht)).1

@[macro_inline] def head (s : Slice view l) (h : s.size=1) :=
  s.stream.get ⟨s.off,by have := s.bound;omega⟩

theorem one (s : Slice view l) (h : s.size=1) : l = [view (s.head h)] := by
  apply List.ext_getElem
  · rw [← s.length,h];rfl
  intro i hi hi'
  simp only [List.length_singleton] at hi'
  obtain rfl : i = 0 := by omega
  exact (s.value 0 (by omega)).symm

end Slice
end Rank2.UniformForest.Balanced
