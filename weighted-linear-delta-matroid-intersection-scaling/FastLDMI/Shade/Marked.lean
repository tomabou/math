import FastLDMI.Shade.Low

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

theorem stay_cross (v : Children n P Q C x M F Z)
    (r : i ∈ part C x.m h) (s : j ∈ C) (e : x.m j ≠ h)
    (w : History n B P Q D (part C x.m h) h x.q M (x.nodes h) (F h) (Z h))
    (a : quiet D (part C x.m h)) : Stay D C i j x (start C x F) 0 := by
  apply Stay.constant
  · rw [at_start v r,at_low r,stay_idle w a]
  have p := (mem_part.mp r).1
  have y : x.m i ≠ x.m j := fun g => e (g.symm.trans (mem_part.mp r).2)
  have z : (start C x F).m i ≠ (start C x F).m j := by
    rw [Armed.label _ _ p,Armed.label _ _ s]; exact fun g => y (v.refines p s g)
  rw [joint,if_neg z,joint,if_neg y,zero_add]

def Witness (D C : Finset V) (i : V) (x y : Store V K) :=
  ∃ j ∈ C, j ∈ D ∧ Stay D C i j x y 0

theorem low_witness (v : Children n P Q C x M F Z)
    (k : ∀ h ∈ sons C x.m, History n B P Q D (part C x.m h) h x.q M
      (x.nodes h) (F h) (Z h))
    (a : ∀ h ∈ sons C x.m, i ∈ part C x.m h → ¬quiet D (part C x.m h) →
      Witness D (part C x.m h) i (tree h x.q (x.nodes h)) (F h).out)
    (g : i ∈ C) (b : ¬quiet D C) :
    Witness D C i x (start C x F) := by
  have u := source v.old.toSurface g
  have r : i ∈ part C x.m (x.m i) := mem_part.mpr ⟨g,rfl⟩
  by_cases w : quiet D (part C x.m (x.m i))
  · obtain ⟨j,s,d⟩ := not_disjoint_iff.mp b
    have e : x.m j ≠ x.m i := fun p => marked (mem_part.mpr ⟨d,p⟩) s w
    exact ⟨j,d,s,stay_cross v r d e (k _ u) w⟩
  obtain ⟨j,s,d,h⟩ := a _ u r w
  exact ⟨j,(mem_part.mp s).1,d,stay_own v r s h⟩

variable [DecidableEq K]

theorem rise (a : Branch P (inside C) h q L l f x.toBed M)
    (i₀ : i ∈ C) (b : ¬quiet D C)
    (v : Witness D C i x y)
    {f' : V → K} {T' : Matrix V V K} {o : Leap.Report V K} (walk : Leap.Trace Q C h y N p f' l o T') :
    Witness D C i (tree h q (.fork l f x.toBed x.nodes)) o.store := by
  obtain ⟨j,r,k,g⟩ := v
  refine ⟨j,r,k,?_⟩
  have w := g.trans (stay_trace walk i₀ r k)
  have d : joint (tree h q (.fork l f x.toBed x.nodes)) i j = joint x i j + l :=
    crown_joint a i j
  rw [Stay,travel_tree,travel_fork b,d]
  apply Close.bigger w
  omega


end
end FastLDMI.Shade
