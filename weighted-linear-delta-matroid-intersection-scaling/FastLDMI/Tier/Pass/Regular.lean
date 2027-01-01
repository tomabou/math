import FastLDMI.Tier.Pass.Kind

/-! # Geometric restrictions on the three phases -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Pass
open Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


structure Regular (t : Policy) (F : Jobs V K k) : Prop where
  good : ∀ i, Stream.Good (F i)
  nested : ∀ i j, i < j → Stream.Uniform (F i) (F j)
  priority : ∀ i j, i < j → high t F i → high t F j
  plain : ∀ i, tiny t F i → (F i).frame = none
  origin : ∀ i, tiny t F i → (F i).origin = (F i).item.hub

theorem old (w : Walk t y p q es x a b) (u : s ∈ es) (n : s.frame = none) :
    s.origin = s.item.hub := by
  induction w with
  | nil => contradiction
  | snoc _ g _ _ ih =>
    rcases List.mem_append.mp u with r|r
    · exact ih r
    obtain rfl := List.mem_singleton.mp r
    cases g.disk with
    | ordinary _ _ => rfl
    | packet _ _ _ => contradiction

theorem regular (w : Walk t y p q es x a b) (g : Sorted t es) :
    Regular t es.get := by
  refine ⟨fun i => Path.records w _ (es.get_mem i),?_,?_,
    fun i h => vacant w (es.get_mem i) h,
    fun i h => old w (es.get_mem i) (vacant w (es.get_mem i) h)⟩
  · exact List.pairwise_iff_get.mp (Path.nested w)
  exact List.pairwise_iff_get.mp g

section


theorem Regular.lower (g : Regular t F) (y : α < β) (x : tiny t F β) : tiny t F α :=
  fun u => x (g.priority α β y u)

theorem Regular.separate (g : Regular t F) (y : α < β) (u : live t e D F α)
    (v : idle t e D F β) : Disjoint (F α).item.scope (F β).item.scope := by
  obtain ⟨i,a,b⟩ := u.2
  exact Finset.disjoint_left.mpr fun j c d =>
    v.2 ⟨i,(g.nested α β y j i c a).mp d,b⟩

theorem Regular.upper (g : Regular t F) (u : idle t e D F α) {i h : V}
    (a : i ∈ (F α).item.scope) (b : h ∈ (F α).item.scope) (c : i ∈ (F β).item.scope)
    (y : α ≤ β ∨ ¬idle t e D F β) : h ∈ (F β).item.scope := by
  rcases lt_trichotomy α β with q|rfl|q
  · exact (g.nested α β q _ _ a b).mp c
  · exact b
  have f : live t e D F β := ⟨g.lower q u.1,
    by_contra fun t₁ => y.resolve_left (not_le_of_gt q) ⟨g.lower q u.1,t₁⟩⟩
  exact (Finset.disjoint_left.mp (g.separate q f u) c a).elim

end

end
end FastLDMI.Tier.Pass
