import FastLDMI.Window.Offered
import FastLDMI.Motion.Transport

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D E : Data V K} {s : State V K} {M : Model D}
  {i j k y t : V} {a b : Option V} {m n : ℕ}
  {f : V → K} {P : Finset V} {T : V → Finset V}

namespace Trace
variable {z : Trace V}

open Polar Polar.Port

theorem local_test {B : Matrix V V K} {r : V → K}
    (q : i ≠ y) (u : f i = 1) (v : f y = 0) (p : r y ≠ 0) :
    KernelTest B {i,y} f r := by
  intro z x b t a e m
  have d (w : V → K) : w ⬝ᵥ z = w i * z i + w y * z y := by
    rw [dotProduct,← sum_subset (subset_univ ({i,y} : Finset V)) (by
      intro j _ n; rw [t _ n,mul_zero]),sum_pair q]
  rw [d,u,v,one_mul,zero_mul,add_zero] at a
  rw [d,a,mul_zero,zero_add] at e
  have j := (mul_eq_zero.mp e).resolve_left p
  have k : z = 0 := by
    ext l
    by_cases h : l ∈ ({i,y} : Finset V)
    · rcases mem_insert.mp h with rfl|r
      · exact a
      obtain rfl := mem_singleton.mp r; exact j
    exact t _ h
  have h := m y (by simp)
  rw [k,mulVec_zero,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    v,smul_zero,zero_add,smul_eq_mul] at h
  have w := (mul_eq_zero.mp h.symm).resolve_right p
  have g := m i (by simp)
  rw [k,mulVec_zero,Pi.zero_apply,w,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul,u,mul_one] at g
  exact ⟨k,g.symm,w⟩

theorem arm (n : i ≠ y) (l : E.hub i = y ∨ E.hub y = i) :
    ∃ k ∈ ({i,y} : Finset V), Distinct E.hub {k} ∧ spread E.hub {k} = {i,y} := by
  rcases l with g|g
  · exact ⟨i,by simp,distinct_iff.mpr (by simp [g,n.symm]),by ext; simp [spread,pointer,g,or_comm,eq_comm]⟩
  exact ⟨y,by simp,distinct_iff.mpr (by simp [g,n]),by ext; simp [spread,pointer,g,or_comm,eq_comm]⟩

theorem Ordered.offer (p : z.Ordered E) (r : z.Opens E D f)
    (u : z.on i) (a : D.hub i = E.hub i) (q : D.hub (z.target i) = E.hub (z.target i))
    (w : f (z.target i) = 0) (x : i ∈ T i) (b : z.target i ∈ T i) :
    (z.roster E f T).pass D i (z.via i) := by
  have n : i ≠ z.target i := fun g => p.passive _ u (g ▸ u)
  obtain ⟨j,m,d,t⟩ := arm (E := D) n (by
    rw [a,q,p.assigned _ u]
    exact (p.cell _ u).symm)
  refine ⟨{j},?_,?_⟩
  · have h : ∀ y ∈ ({i,z.target i} : Finset V), y ∈ T i := by
      intro y k; rcases mem_insert.mp k with rfl|z
      · exact x
      obtain rfl := mem_singleton.mp z; exact b
    have y : D.hub j ∈ ({i,z.target i} : Finset V) := by
      rw [← t]; simp [spread,pointer]
    rintro (k|k) v <;> simp [twins] at v <;> subst k
    · exact h _ y
    exact h _ m
  rw [Complete,pack_probes,packed,probes_reg,t]
  refine ⟨d,local_test n (r.lead u) ((r.partner u (p.assigned _ u) (p.passive _ u)).trans w) ?_⟩
  have e := (p.links _ u).2.1
  cases l : z.via i with
  | none => rw [l] at e; change D.c _ ≠ 0; rw [r.source]; exact e
  | some j =>
    rw [l] at e
    simpa [row,roster,Roster.border,edge,p.passive _ u] using e

end Trace

end
end FastLDMI.Gliding
