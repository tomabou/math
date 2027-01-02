import NR15.Tier.Capacity
import NR15.Tier.Restriction

/-!
The projected metric conclusion survives the same subcube lifts and
linear projection as the support conclusion.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open Active Finset Incidence
variable {F R I J M N : Type} [Field F] [DecidableEq I] [DecidableEq J]
  [Fintype I] [Fintype J] [Fintype R]
  [AddCommGroup M] [AddCommGroup N] [Module F M] [Module F N]

def Travels (F : Type) [Field F] [Module F M] (v : Label I → M) (n : ℕ) :=
  ∀ key, Price key → ∀ K, ∃ E, Connects E (greedy F v key) ∧ length K E ≤ K.card*n

theorem paths [Nontrivial I] (A : I × Bool → R → F)
    (links : ∀ key, Linked A key)
    (full : Function.Surjective (NR53.Wedge.extend (F := F) A)) :
    Travels F (vector A) (Nat.log 2 (Fintype.card I) + 1) := by
  intro key h K
  obtain ⟨s,r⟩ := (laws A key h (links key)).complete (leaf A key h (links key))
  obtain ⟨e,t,d⟩ := r.travel K
  have inc (x : Label I) (hx : x ∈ greedy F (vector A) key) : x ∈ s := by
    by_contra m
    have k := size A key h full (insert x s) (by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact r.good _ hy)
    rw [card_insert_of_notMem m,r.number,card_univ] at k
    omega
  exact ⟨e,fun f eq x hx y hy => t f eq x (inc x hx) y (inc y hy),by simpa using d⟩

omit [Fintype J] in
theorem Padding.metric (p : Padding I J) (K : Label I) (x y : Label J) :
    distance K (p.pull x) (p.pull y) ≤ distance (K.image p.f) x y := by
  unfold distance
  rw [← card_image_of_injective _ p.inj]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨u,r⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_image_of_mem _ u,by simpa [bits,mem_pull] using r⟩

theorem Travels.restrict {v : Label I → M} {u : Label J → N} {n : ℕ}
    (h : Travels F u n) (p : Padding I J) (f : N →ₗ[F] M)
    (r : ∀ x, ∃ t : F, t ≠ 0 ∧ v x = t • f (u (p.lift x))) :
    Travels F v n := by
  intro k price K
  obtain ⟨w,b,ord⟩ := p.first price
  obtain ⟨s,q,g⟩ := h w b (K.image p.f)
  let app (e : Edge J) : Edge I := (p.pull e.1,p.pull e.2)
  refine ⟨s.image app,?_,?_⟩
  · have inc (x : Label I) (hx : x ∈ greedy F v k) : p.lift x ∈ greedy F u w := by
      rw [greedy_of_rescale (v := f ∘ (u ∘ p.lift)) F r k] at hx
      have a := greedy_map_subset f (u ∘ p.lift) k hx
      intro z
      apply a
      refine before_le ?_ z
      intro y hy
      obtain ⟨t,l,rfl⟩ := ord x y hy
      exact mem_before (key := k) (x := t) F (u ∘ p.lift) l
    intro b eq x hx y hy
    simpa [p.pull_lift] using q (b ∘ p.pull)
      (fun e he => eq _ (mem_image_of_mem app he)) _ (inc x hx) _ (inc y hy)
  · rw [card_image_of_injective _ p.inj] at g
    exact (image_cost s app (fun e => distance K e.1 e.2)).trans
      ((sum_le_sum (fun e _ => p.metric K e.1 e.2)).trans g)

end NR15.Tier.Exterior
