import FastLDMI.Window.Recode.Implant

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

open Tier.Sectional
variable {A B : Matrix U U K} {T : Matrix V V K} {k : V}

variable {y z : Store V K} {N : Matrix V V K} {H : V → Prop}

structure Ready (P : Input V K) (C : V → Prop) (n : ℕ)
    (x : Store V K) (L : Matrix V V K) : Prop where
  forest : Forest P C x L
  normal : Tier.Normal n .empty C x

/-- Fields accessed on a closed side of a splice remain intact. -/
structure Holds (C : V → Prop) (x z : Store V K) (L M : Matrix V V K) : Prop where
  m : ∀ i, C i → z.m i = x.m i
  q : ∀ i, C i → z.q i = x.q i
  b : ∀ i j, C i → C j → z.B i j = x.B i j
  child : ∀ i, C i → z.nodes i = x.nodes i
  map : ∀ i j, C i → C j → M i j = L i j

def Sealed (C : V → Prop) (z : Store V K) := ∀ i, C (z.m i) ↔ C i

namespace Holds
variable (u : Holds C x z L M)
include u

theorem keep (s : Ready P C n x L) : Ready P C n z M := by
  have d : ∀ i, C i → region C z.m (z.m i) = region C x.m (x.m i) := by
    intro i k
    ext j
    exact and_congr_right fun p => by rw [u.m _ k,u.m _ p]
  have w (i) (k : C i) : Arbor.Real P (region C z.m (z.m i)) (z.m i)
      z.q M (z.nodes (z.m i)) := by
    rw [d _ k,u.m _ k,u.child _ (s.forest.internal k)]
    exact (s.forest.stored _ k).congr rfl
      ⟨fun j v => u.q _ v.1,fun j r v y => u.map _ _ v.1 y.1⟩
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,w⟩,?_⟩
  · intro i k
    rw [u.m _ k,u.m _ (s.forest.internal k)]
    exact s.forest.fixed _ k
  · intro i k
    rw [d _ k,u.m _ k]
    have a := s.forest.faces _ k
    refine ⟨a.center,a.mate,a.isolated,?_,?_,?_,?_⟩
    · intro j p
      rw [u.q _ (s.forest.internal k),u.q _ p.1];exact a.parity _ p
    · intro v
      rw [u.map _ _ (s.forest.internal k) (s.forest.internal k)];exact a.point v
    · intro W _ _ p t
      rw [show M.submatrix p p = L.submatrix p p from
        Matrix.ext fun i j => u.map _ _ (t.mem i).1 (t.mem j).1]
      exact a.unit t
    intro W _ _ p t j r
    have ag : Arbor.Agrees (region C x.m (x.m i)) x.q z.q L M :=
      ⟨fun _ b => u.q _ b.1,fun _ _ b c => u.map _ _ b.1 c.1⟩
    rw [ag.tile t P];exact a.good t j r
  · intro i j v y h
    rw [u.map _ _ v y] at h
    rw [u.m _ v,u.m _ y];exact s.forest.block _ _ v y h
  · intro i j v y h
    rw [u.b _ _ v y] at h
    rw [u.q _ v,u.q _ y];exact s.forest.price _ _ v y h
  · intro W _ _ p t
    rw [show z.B.submatrix p p = x.B.submatrix p p from
      Matrix.ext fun i j => u.b _ _ (t.mem i) (t.mem j),
      show z.m ∘ p = x.m ∘ p from funext fun i => u.m _ (t.mem i),
      show M.submatrix p p = L.submatrix p p from
      Matrix.ext fun i j => u.map _ _ (t.mem i) (t.mem j)]
    exact s.forest.contact t
  intro i k
  rw [d _ k,u.m _ k,u.child _ (s.forest.internal k)]
  exact s.normal _ k

end Holds

end Recode

end
end FastLDMI.Gliding
