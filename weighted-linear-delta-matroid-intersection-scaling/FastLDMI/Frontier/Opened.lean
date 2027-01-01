import FastLDMI.Frontier.Probe

/-!
# Opening a stored packet

One matrix carries both the global equations and the branch trial.
The global system includes two auxiliaries. Its branch trial omits
the upper one, even when both turns concern the same physical axis.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

theorem Fits.ignore (d : u ∉ E) (b : V) :
    Fits (G + tie K b u) E x t ↔ Fits G E x t := by
  have z (s : Supp E t) (i : V) :
      ((G + tie K b u) *ᵥ joined x t) (inl i) = (G *ᵥ joined x t) (inl i) := by
    rw [add_mulVec,Pi.add_apply,tie_mv]
    simp [joined,s _ d]
  have w (j : U) (h : j ∈ E) :
      ((G + tie K b u) *ᵥ joined x t) (inr j) = (G *ᵥ joined x t) (inr j) := by
    have f : j ≠ u := by rintro rfl; exact d h
    rw [add_mulVec,Pi.add_apply,tie_mv]
    simp [f]
  constructor
  · exact fun e => ⟨e.support,fun i => (z e.support i).symm.trans (e.phys i),
      fun j h => (w j h).symm.trans (e.aux j h)⟩
  · exact fun e => ⟨e.support,fun i => (z e.support i).trans (e.phys i),
      fun j h => (w j h).trans (e.aux j h)⟩

theorem Pull.ignore (c : Pull G E A) (d : u ∉ E) (b : V) :
    Pull (G + tie K b u) E A := by
  refine ⟨c.iso,alt_sum c.alt (spoke_alt _ _),fun x => ?_,fun x t s e f =>
    c.unique _ _ _ ((Fits.ignore d b).mp e) ((Fits.ignore d b).mp f)⟩
  rw [c.solution]
  exact exists_congr fun t => (Fits.ignore d b).symm

namespace Packet
variable (F : Packet V K) {w : U}

def opened (G : Grid V U K) (w u : U) :=
  relocate ((act U F.linear)ᵀ * (relocate G F.hub w + pad U (-F.skew)) * act U F.linear)
    F.initial u

variable {F}

theorem Valid.opened (v : F.Valid p) (c : Pull G E A) (d : w ∉ E) (e : u ∉ insert w E) :
    Pull (F.opened G w u) (insert u (insert w E)) (A * F.change) := by
  have y := ((((c.swap d F.hub).contact v.alt).linear v.basis.unit).swap e F.initial)
  simpa only [Packet.opened,change,Matrix.mul_assoc] using y

theorem Valid.test_opened (v : F.Valid p) (g : Alt G) (w u : U) :
    Pull (F.opened G w u) {u} (turn K {F.hub} * (slide (-core G) * F.change)) := by
  have y := ((((Pull.omitted g F.hub w).contact v.alt).linear v.basis.unit).swap
    (notMem_empty u) F.initial)
  simpa only [Packet.opened,insert_empty_eq,change,Matrix.mul_assoc] using y

end Packet
end
end FastLDMI.Polar.Frontier
