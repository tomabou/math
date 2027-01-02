import NR15.Tier.Restore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Supplement a restricted threshold basis with one independent
response for each omitted arm. No existence assumption on the
successful side choice is needed. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Submodule Set Module
variable {F M N C Y L J I : Type} [Field F] [AddCommGroup M] [Module F M]
  [AddCommGroup N] [Module F N] [AddCommGroup C] [Module F C]

theorem supplement [Fintype I] [Fintype J] {u : I → M}
    (v : J → M) (e : LinearIndependent F u)
    (g : ∀ j, ∃ f : Dual F M, (∀ i, f (u i) = 0) ∧ f (v j) ≠ 0 ∧
      ∀ k, k ≠ j → f (v k) = 0) :
    LinearIndependent F (Sum.elim u v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c z
  rw [Fintype.sum_sum_type] at z
  simp only [Sum.elim_inl,Sum.elim_inr] at z
  have hit (j : J) : c (Sum.inr j) = 0 := by
    obtain ⟨f,h,q,w⟩ := g j
    have y := congrArg f z
    simp only [map_add,map_sum,map_smul,h,smul_zero,Finset.sum_const_zero,zero_add,map_zero] at y
    rw [Finset.sum_eq_single j] at y
    · exact (mul_eq_zero.mp y).resolve_right q
    · intro k _ n; rw [w k n,smul_zero]
    · simp
  simp only [hit,zero_smul,Finset.sum_const_zero,add_zero] at z
  exact fun j => Sum.rec (Fintype.linearIndependent_iff.mp e (c ∘ Sum.inl) z) hit j

namespace Supplement

abbrev missing (keep : L → Y) (k : J → F) (best : Set J) :=
  {p : Y × J // p.1 ∉ range keep ∧ p.2 ∈ best ∧ k p.2 ≠ 0}

def gain (w : Y → ℤ) : Option Y → ℤ
  | none => 0
  | some y => w y

def outcome (u : J → N) (v : Y → M) (T : J → M →ₗ[F] N) : Option Y × J → N
  | (none,j) => u j
  | (some y,j) => T j (v y)

def sub (keep : L → Y) (p : Option L × J) := (Option.map keep p.1,p.2)

def add (keep : L → Y) (k : J → F) (best : Set J) (p : missing keep k best) :=
  (some p.val.1,p.val.2)

def combined (keep : L → Y) (k : J → F) (best : Set J) (l : I → Option L × J) :=
  Sum.elim (sub keep ∘ l) (add keep k best)

variable {c : M →ₗ[F] C} {port : M →ₗ[F] N} {keep : L → Y}
  {k : J → F} {best : Set J} {a : J → ℤ} {w : Y → ℤ}
  {v : Y → M} {u : J → N} {T : J → M →ₗ[F] N} {l : I → Option L × J}
  (prof : Tiers F (c ∘ v) w keep) (dom : Dominates k a best)
  (iso : ∀ j x, c x = 0 → T j x = k j • port x)
  (localT : Tiers F (outcome u v T ∘ sub keep) (score (gain w) a ∘ sub keep) l)

include prof dom iso localT in
theorem complete (d : ℤ) :
    above F (outcome u v T ∘ combined keep k best l)
      (score (gain w) a ∘ combined keep k best l) d =
    above F (outcome u v T) (score (gain w) a) d := by
  let S := above F (outcome u v T ∘ combined keep k best l)
    (score (gain w) a ∘ combined keep k best l) d
  have old : above F (outcome u v T ∘ sub keep) (score (gain w) a ∘ sub keep) d ≤ S := by
    rw [← localT.complete]
    exact above_comp_le F (outcome u v T ∘ combined keep k best l)
      (score (gain w) a ∘ combined keep k best l) (Sum.inl : I → I ⊕ missing keep k best) _
  refine le_antisymm (above_comp_le _ _ _ _ _) (above_le ?_)
  rintro ⟨_|y,j⟩ h
  · exact old (mem_above (y := (none,j)) (w := score (gain w) a ∘ sub keep) F (outcome u v T ∘ sub keep) h)
  have m : above F (joint v T) (score w a) d ≤ S := by
    rw [← restore prof dom T port iso]
    apply above_le
    rintro ⟨⟨y',j'⟩,r⟩ h'
    by_cases e : y' ∈ range keep
    · obtain ⟨t,rfl⟩ := e
      exact old (mem_above (y := (some t,j')) (w := score (gain w) a ∘ sub keep) F (outcome u v T ∘ sub keep) h')
    have jbest : j' ∈ best := r.resolve_left e
    by_cases nz : k j' ≠ 0
    · exact mem_above (y := Sum.inr (⟨(y',j'),e,jbest,nz⟩ : missing keep k best))
        (w := score (gain w) a ∘ combined keep k best l) F (outcome u v T ∘ combined keep k best l) h'
    obtain ⟨x,q,b⟩ := prof.contact_lift y'
    have hs : above F (v ∘ keep) (w ∘ keep) (w y') ≤ S.comap (T j') := by
      apply above_le
      intro t p
      exact old (mem_above (y := (some t,j')) (w := score (gain w) a ∘ sub keep)
        F (outcome u v T ∘ sub keep) (show d ≤ w (keep t) + a j' from
          (show d ≤ w y' + a j' from h').trans (add_le_add_left p _)))
    have eq := iso j' _ b
    rw [not_not.mp nz,zero_smul,map_sub,sub_eq_zero] at eq
    change T j' (v y') ∈ S
    rw [eq]
    exact hs q
  exact m (mem_above (y := (y,j)) (w := score w a) F (joint v T) h)

def Separates (u : J → N) (v : Y → M) (T : J → M →ₗ[F] N)
    (k : J → F) (keep : L → Y) : Prop :=
  ∀ y ∉ range keep, ∃ f : Dual F N, (∀ j, f (u j) = 0) ∧
    (∀ j, f (T j (v y)) = k j) ∧ ∀ j y', y' ≠ y → f (T j (v y')) = 0

variable (sep : Separates u v T k keep) (one : best.Subsingleton)
include localT sep one in
theorem independent [Finite I] [Finite Y] [Finite J] :
    LinearIndependent F (outcome u v T ∘ combined keep k best l) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (missing keep k best)
  rw [show outcome u v T ∘ combined keep k best l =
      Sum.elim ((outcome u v T ∘ sub keep) ∘ l) (outcome u v T ∘ add keep k best) by
    funext i;cases i <;> rfl]
  apply supplement (outcome u v T ∘ add keep k best) localT.independent
  intro p
  obtain ⟨f,ho,hk,hz⟩ := sep p.val.1 p.property.1
  refine ⟨f,?_,(hk p.val.2).trans_ne p.property.2.2,?_⟩
  · intro i
    change f (outcome u v T (sub keep (l i))) = 0
    obtain ⟨_|t,j⟩ := l i
    · exact ho j
    · exact hz j _ fun e => p.property.1 ⟨t,e⟩
  · intro q hq
    apply hz q.val.2 q.val.1
    exact fun e => hq (Subtype.ext (Prod.ext e (one q.property.2.1 p.property.2.1)))

include prof dom iso localT sep one in
theorem tiers [Finite I] [Finite Y] [Finite J] :
    Tiers F (outcome u v T) (score (gain w) a) (combined keep k best l) :=
  ⟨independent localT sep one,complete prof dom iso localT⟩

end Supplement
end NR15.Tier
