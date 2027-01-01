import FastLDMI.TS2.Gauge.ProbeReg

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Motion Scan Port
variable {m : V → V} {D : Decision V K} {s : Scan.State (H V) K}
    {r₀ : ℤ}

def Sees (m : V → V) (B : Matrix V V K) (h : V) (D : Decision V K) :=
  ∀ i, D.down m i → ∀ f : V → K, f ⬝ᵥ D.column i ≠ 0 →
    Star.Pass (Motion.head m {h}) (Motion.extend B) (Motion.source _ _) (extra f)

theorem actual (u : Base m B {h}) (w : Stopped m B {h})
    (x : s.Closed u.proper.model) :
    Sees m B h (Motion.plan m B {h} s) := by
  intro i d f n
  let E := problem m B {h}
  by_contra k
  have a : ¬s.detects (extra f) := mt ((x.detects_iff u.proper _).mp) k
  have b : s.Silent (RingHom.id K) (extra f) := by
    intro j v
    change extra f ⬝ᵥ s.vector j = 0
    rw [Scan.State.vector_dot]
    exact not_ne_iff.mp fun c => a ⟨j,v,c⟩
  have c := x.valid.final_out ((u.active_iff w x i).mp d)
  have t : extra f ⬝ᵥ s.finalCol E (inl i) = 0 := x.kills b c
  apply n
  rw [←u.project w x (.inl d)]
  simpa [extra,dotProduct,Fintype.sum_sum_type,pos,E] using t

theorem Packet.reserve (a : Packet P h b₀ f) (d : Arbor.Forest P All y L) (l : ℤ) :
    Reserve y.m (tight y.q y.B) h b₀ (keep y.q l (pull L f)) := by
  refine ⟨a.apart,by simp [keep,a.zero_at d _ a.two],?_,?_,?_⟩
  · exact d.toSurface.isolated_at (P:=P) (by intro i p;rw [mem_singleton.mp p];exact a.two)
  · intro i;simp [tight,lead,a.none d]
  intro i;simp [tight,lead,a.right d]

theorem Packet.down (a : Packet P h b₀ f) (d : Arbor.Forest P All y L)
    (r : Sees y.m (tight y.q y.B) h D)
    (p : Floor y.q (pull L f) l) (k : D.down y.m i)
    (v : keep y.q l (pull L f) ⬝ᵥ D.column i ≠ 0) :
    ∃ S, Offer P h b₀ f S ∧ cost P.pay S = l - y.q h :=
  (a.mark d p).mpr ((a.reserve d l).pass (r i k _ v))

end Gauge

end
end FastLDMI.TS2
