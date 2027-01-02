import NR15.Tier.StudyVanishing
import NR15.Tier.Projection
/-! The real-only projection has precisely the original kernel.
Selections with old auxiliary pairs map to zero separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal Chart
variable {F : Type} [Field F] {p h : ℕ}

def unextended (h : ℕ) (J : Selection p) := Extra.encode J (∅ : Selection h)

theorem plain (K : Selection (p+h)) :
    (∃ J, unextended h J = K) ∨ (∃ i : Fin h, Fin.natAdd p i ∈ K) := by
  by_cases v : Extra.back p h K = ∅
  · have w := Extra.recover (p:=p) (h:=h) K
    rw [v] at w
    exact .inl ⟨_,w⟩
  obtain ⟨i,h⟩ := nonempty_iff_ne_empty.mpr v
  exact .inr ⟨i,(Extra.back_iff K i).mp h⟩

theorem restricted (J : Selection p) (h : ℕ) :
    Option.map (up (p:=p) h) '' SignedTerminal.region J = SignedTerminal.region (unextended h J) := by
  ext i
  cases i with
  | none => exact iff_of_true ⟨none,Set.mem_insert _ _,rfl⟩ (Set.mem_insert _ _)
  | some i =>
    obtain ⟨z,rfl⟩ := (split p h).surjective i
    cases z with
    | inl j =>
      change Option.map (up (p:=p) h) (some j) ∈ _ ↔ some (up h j) ∈ _
      have im {X Y : Type} {e : X → Y} (n : Function.Injective e) (u : X) (s : Set X) :
          e u ∈ e '' s ↔ u ∈ s :=
        ⟨fun ⟨i,m,y⟩ => n y ▸ m,fun m => ⟨_,m,rfl⟩⟩
      rw [im (Option.map_injective (closed p h).inj)]
      simp [SignedTerminal.region,up,unextended]
    | inr j =>
      have y : some (down p j) ∉ SignedTerminal.region (unextended h J) := by simp [SignedTerminal.region,down,unextended]
      refine iff_of_false ?_ y
      rintro ⟨_|k,_,e⟩
      · contradiction
      exact near_ne_far k.1 j.1 (Prod.mk.inj (Option.some.inj e)).1

theorem in_front (J : Selection p) (h : ℕ) (i : Chart.Axis (p+h))
    (m : i.1 ∈ unextended h J) : i ∈ Set.range (up (p:=p) h) := by
  obtain ⟨z,rfl⟩ := (split p h).surjective i
  cases z with
  | inl j => exact ⟨j,rfl⟩
  | inr j =>
    change Fin.natAdd p j.1 ∈ Extra.encode J (∅ : Selection h) at m
    exact (notMem_empty j.1 ((Extra.mem_last ..).mp m)).elim

theorem greedy_section {I J M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module F M] [Module F N] {k : I → ℤ} {v : I → M} {c : J → I}
    (a : M →ₗ[F] N) (g : N →ₗ[F] M)
    (e : ∀ i, g (a (v (c i))) = v (c i))
    (z : ∀ j, j ∉ Set.range c → a (v j) = 0) (j : J) :
    c j ∈ greedy F v k ↔ j ∈ greedy F (a ∘ v ∘ c) (k ∘ c) := by
  constructor
  · intro h
    have u : g ∘ (a ∘ v ∘ c) = v ∘ c := funext e
    have t := greedy_map_subset g (a ∘ v ∘ c) (k ∘ c)
    rw [u] at t
    exact t (greedy_precomp_subset F v k c h)
  intro h
  apply (greedy_map_subset a v k)
  intro m
  apply h
  have t : before F (a ∘ v) k (c j) ≤ before F (a ∘ v ∘ c) (k ∘ c) j := by
    apply before_le
    intro i l
    by_cases q : i ∈ Set.range c
    · obtain ⟨i,rfl⟩ := q
      exact mem_before (key:=k ∘ c) (x:=i) (y:=j) F (a ∘ v ∘ c) l
    rw [Function.comp_apply,z i q]
    exact Submodule.zero_mem _
  exact t m

end NR15.Tier.Study
