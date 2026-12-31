import NR53.Weak

/-! W.3. Cut-based geometry of a simultaneous price change. Each site
has its incident positive edges. Two different sites are separated by
an incident edge from each end. This description works also for stars,
coincident singleton locations and the tree with just one site. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {r e v : ℕ}

structure Locations (r e v : ℕ) where
  site : Fin r → Fin v
  star : Fin v → Selection e
  color : Fin v → Bool

namespace Locations

variable {G : Locations r e v} {D : Prices r e}
  {u : Fin v → ℕ} {x y : Fin r}

structure Fits (G : Locations r e v) (D : Prices r e) : Prop where
  same : ∀ x y, G.site x = G.site y → D.same x y
  positive : ∀ k i, i ∈ G.star k → 0 < D.len i
  separate : ∀ x y, G.site x ≠ G.site y →
    ∃ i ∈ G.star (G.site x), ¬ (x ∈ D.side i ↔ y ∈ D.side i)
  proper : ∀ k l, G.color k = G.color l → k ≠ l → Disjoint (G.star k) (G.star l)

def toll (G : Locations r e v) (u : Fin v → ℕ) (k : Fin v) (i : Fin e) : ℕ :=
  if i ∈ G.star k then u k else 0

def drop (G : Locations r e v) (u : Fin v → ℕ) (i : Fin e) : ℕ :=
  ∑ k, G.toll u k i

def move (G : Locations r e v) (D : Prices r e) (u : Fin v → ℕ) : Prices r e :=
  ⟨fun i => D.price i + u (G.site i),D.side,fun i => D.len i - G.drop u i⟩

theorem toll_le (G : Locations r e v) (u : Fin v → ℕ) (k : Fin v) (i : Fin e) :
    G.toll u k i ≤ G.drop u i :=
  single_le_sum (f := fun j => G.toll u j i) (fun _ _ => Nat.zero_le _) (mem_univ k)

def Legal (G : Locations r e v) (D : Prices r e) (u : Fin v → ℕ) :=
  ∀ i, G.drop u i ≤ D.len i

theorem Fits.legal (g : G.Fits D)
    (independent : ∀ k l, 0 < u k → 0 < u l → G.color k = G.color l)
    (short : ∀ k i, i ∈ G.star k → u k ≤ D.len i) : G.Legal D u := by
  intro i
  by_cases h : ∃ k, i ∈ G.star k ∧ 0 < u k
  · obtain ⟨k,hk,hp⟩ := h
    unfold drop
    rw [sum_eq_single k]
    · rw [toll,ite_eq_left hk]
      exact short k i hk
    · intro j _ ne
      unfold toll
      split
      · rename_i hj
        by_contra! z
        have d := g.proper j k (independent j k (Nat.pos_of_ne_zero z) hp) ne
        exact disjoint_left.mp d hj hk
      · rfl
    · simp
  · have z (k : Fin v) : G.toll u k i = 0 := by
      unfold toll
      split
      · rename_i hi
        exact Nat.eq_zero_of_not_pos (fun pos => h ⟨k,hi,pos⟩)
      · rfl
    simp [drop,z]

theorem Fits.zero (g : G.Fits D) (h : G.site x = G.site y) : D.dist x y = 0 := by
  rw [Prices.edge]
  apply sum_eq_zero
  intro i _
  by_cases a : D.len i = 0
  · simp [a]
  · exact ite_eq_left (g.same x y h i a)

theorem Fits.kept (g : G.Fits D) (u : Fin v → ℕ)
    (h : G.site x = G.site y) : (G.move D u).dist x y = 0 := by
  rw [Prices.edge]
  apply sum_eq_zero
  intro i _
  by_cases a : D.len i = 0
  · simp [move,a]
  · exact ite_eq_left (g.same x y h i a)

theorem Fits.separating (g : G.Fits D) (ne : G.site x ≠ G.site y) (u : Fin v → ℕ) :
    u (G.site x) + u (G.site y) ≤
      ∑ i, if (x ∈ D.side i ↔ y ∈ D.side i) then 0 else G.drop u i := by
  let f := fun (k : Fin v) (i : Fin e) =>
    if (x ∈ D.side i ↔ y ∈ D.side i) then 0 else G.toll u k i
  let a := fun k => ∑ i, f k i
  have h₁ : u (G.site x) ≤ a (G.site x) := by
    obtain ⟨i,hi,s⟩ := g.separate x y ne
    have t := single_le_sum (s := univ) (f := f (G.site x))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa only [a,f,toll,ite_eq_right s,ite_eq_left hi] using t
  have h₂ : u (G.site y) ≤ a (G.site y) := by
    obtain ⟨i,hi,s⟩ := g.separate y x ne.symm
    have e : ¬ (x ∈ D.side i ↔ y ∈ D.side i) := fun eq => s eq.symm
    have t := single_le_sum (s := univ) (f := f (G.site y))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa only [a,f,toll,ite_eq_right e,ite_eq_left hi] using t
  calc
    _ ≤ a (G.site x) + a (G.site y) := Nat.add_le_add h₁ h₂
    _ = ∑ k ∈ {G.site x,G.site y}, a k := by simp [ne]
    _ ≤ ∑ k, a k := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by
      unfold a f
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      split <;> simp [*,drop]

theorem Fits.cross (g : G.Fits D) (ne : G.site x ≠ G.site y) (hu : G.Legal D u) :
    (G.move D u).dist x y + u (G.site x) + u (G.site y) ≤ D.dist x y := by
  have a := g.separating ne u
  rw [Prices.edge,Prices.edge,add_assoc,← Nat.cast_add]
  apply (add_le_add le_rfl (Nat.cast_le.mpr a)).trans
  rw [Nat.cast_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  dsimp only [move]
  have := hu i
  by_cases h : x ∈ D.side i ↔ y ∈ D.side i <;> simp [h]
  omega

theorem odd {S : Selection r} (h : D.oddSides S) (G : Locations r e v) (u : Fin v → ℕ) :
    (G.move D u).oddSides S := by
  intro i hi
  change D.len i - G.drop u i ≠ 0 at hi
  exact h i (by omega)

end Locations
end NR53
