import NR15.Tier.Projection

/-!
Weighted restriction and restoration of a heavy child.  The same
side choice serves *all* discarded arms.  No assumption is made that
a nonsingular side choice exists.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule

variable {F Y J L H M N C P : Type} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] [AddCommGroup C] [Module F C]
  [AddCommGroup P] [Module F P]

def score (w : Y → ℤ) (a : J → ℤ) (p : Y × J) : ℤ := w p.1 + a p.2

def joint (v : Y → M) (T : J → M →ₗ[F] N) (p : Y × J) : N := T p.2 (v p.1)

section Replace
variable {v : Y → M} {u : J → N} {w : Y → ℤ} {a : J → ℤ}
  {r : L → Y} {s : H → J}

theorem Tiers.bilinear (h : Tiers F v w r) (g : Tiers F u a s)
    (B : M →ₗ[F] N →ₗ[F] P) (d : ℤ) :
    above F (fun p : L × H => B (v (r p.1)) (u (s p.2))) (score (w ∘ r) (a ∘ s)) d =
    above F (fun p : Y × J => B (v p.1) (u p.2)) (score w a) d := by
  let U := above F (fun p : L × H => B (v (r p.1)) (u (s p.2)))
    (score (w ∘ r) (a ∘ s)) d
  apply le_antisymm
  · exact above_comp_le F (fun p : Y × J => B (v p.1) (u p.2)) (score w a) (Prod.map r s) d
  apply above_le
  rintro ⟨y, j⟩ hy
  change d ≤ w y + a j at hy
  have left : above F (v ∘ r) (w ∘ r) (w y) ≤ U.comap (B.flip (u j)) := by
    apply above_le
    intro i hi
    change w y ≤ w (r i) at hi
    have right : above F (u ∘ s) (a ∘ s) (a j) ≤ U.comap (B (v (r i))) := by
      apply above_le
      intro l hl
      change a j ≤ a (s l) at hl
      exact mem_above (y := (i,l)) (w := score (w ∘ r) (a ∘ s)) F
        (fun p : L × H => B (v (r p.1)) (u (s p.2))) (hy.trans (add_le_add hi hl))
    exact right (g.expand (y := j) le_rfl)
  exact left (h.expand (y := y) le_rfl)

theorem Tiers.contact_lift {c : M →ₗ[F] C}
    (h : Tiers F (c ∘ v) w r) (y : Y) :
    ∃ x ∈ above F (v ∘ r) (w ∘ r) (w y), c (v y - x) = 0 := by
  have m : c (v y) ∈ (above F (v ∘ r) (w ∘ r) (w y)).map c := by
    rw [above_map]
    exact h.expand (y := y) le_rfl
  obtain ⟨x, hx, e⟩ := mem_map.mp m
  exact ⟨x, hx, by rw [map_sub, e, sub_self]⟩

end Replace

/-- A choice is retained if its heavy arm was kept at the contact, or
its side member is one of the selected best members. -/
def retained (r : L → Y) (best : Set J) : Set (Y × J) :=
  {p | p.1 ∈ range r ∨ p.2 ∈ best}

def Dominates (k : J → F) (a : J → ℤ) (best : Set J) : Prop :=
  ∀ j, k j ≠ 0 → ∃ t ∈ best, k t ≠ 0 ∧ a j ≤ a t

theorem exists_dominating [Finite J] (k : J → F) (a : J → ℤ) :
    ∃ best : Set J, best.Subsingleton ∧ Dominates k a best := by
  classical
  let := Fintype.ofFinite J
  let S := Finset.univ.filter (fun j => k j ≠ 0)
  by_cases n : S.Nonempty
  · obtain ⟨t, ht, ge⟩ := Finset.exists_max_image S a n
    exact ⟨{t}, subsingleton_singleton,
      fun j nj => ⟨t, rfl, (Finset.mem_filter.mp ht).2,
        ge j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nj⟩)⟩⟩
  · exact ⟨∅, subsingleton_empty,
      fun j nj => False.elim (n ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nj⟩⟩)⟩

/-- WT3, abstracted only over the multilinear contraction. On a vector
with all contact coordinates zero only the Pfaffian term survives. -/
theorem restore {v : Y → M} {w : Y → ℤ} {a : J → ℤ} {c : M →ₗ[F] C}
    {r : L → Y} {k : J → F} {best : Set J}
    (h : Tiers F (c ∘ v) w r) (dom : Dominates k a best)
    (T : J → M →ₗ[F] N) (port : M →ₗ[F] N)
    (isolated : ∀ j x, c x = 0 → T j x = k j • port x) (d : ℤ) :
    above F (joint v T ∘ ((↑) : retained r best → Y × J)) (score w a ∘ (↑)) d =
    above F (joint v T) (score w a) d := by
  let D := retained r best
  let U := above F (joint v T ∘ ((↑) : D → Y × J)) (score w a ∘ (↑)) d
  apply le_antisymm (above_comp_le _ _ _ _ _)
  apply above_le
  rintro ⟨y, j⟩ hj
  change d ≤ w y + a j at hj
  change T j (v y) ∈ U
  obtain ⟨x, hx, hz⟩ := h.contact_lift y
  have lift (t : J) (ht : d ≤ w y + a t) : T t x ∈ U := by
    have m : above F (v ∘ r) (w ∘ r) (w y) ≤ U.comap (T t) := by
      apply above_le
      intro i hi
      have e : (r i,t) ∈ D := Or.inl ⟨i, rfl⟩
      exact mem_above (y := ⟨(r i,t), e⟩) (w := score w a ∘ ((↑) : D → Y × J)) F
        (joint v T ∘ (↑)) (ht.trans (add_le_add_left hi _))
    exact m hx
  suffices H : T j (v y - x) ∈ U by
    have u := U.add_mem H (lift j hj)
    rwa [← map_add, sub_add_cancel] at u
  rw [isolated j _ hz]
  by_cases e : k j = 0
  · simp [e]
  obtain ⟨t, ht, ne, ge⟩ := dom j e
  have hp : d ≤ w y + a t := hj.trans (add_le_add_right ge _)
  have mem : T t (v y) ∈ U :=
    mem_above (y := ⟨(y,t), Or.inr ht⟩) (w := score w a ∘ ((↑) : D → Y × J)) F
      (joint v T ∘ (↑)) hp
  have u := U.sub_mem mem (lift t hp)
  rw [← map_sub, isolated t _ hz] at u
  simpa only [smul_smul, div_mul_cancel₀ _ ne] using U.smul_mem (k j / k t) u

end NR15.Tier
