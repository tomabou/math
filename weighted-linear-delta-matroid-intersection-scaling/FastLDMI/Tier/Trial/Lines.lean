import FastLDMI.Tier.Trial.Ticket

/-!
# Trial kernels and the physical readout on the one computed grid

A comparison of principal blocks suffices. The independent grid used in
the induction is eliminated from the trial tests and from the readout.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

variable {D₀ J₀ : Finset (Fin m)} {h b : Fin m} {x : Fin m ⊕ Fin n → K}

theorem EqualOn.mv (e : EqualOn (active C E) R S) (y : ∀ i ∈ D₀, C i)
    (p : Supp (D₀.disjSum E) x) {j : Fin m ⊕ Fin n} (g : active C E j) :
    (R *ᵥ x) j = (S *ᵥ x) j := by
  unfold mulVec dotProduct
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ D₀.disjSum E
  · have u : active C E i := by
      cases i with
      | inl k => exact y k (by simpa using h)
      | inr k => exact (show k ∈ E by simpa using h)
    exact congrArg (· * x i) (e j i g u)
  simp [p i h]

theorem EqualOn.kernel (e : EqualOn (active C E) R S) (y : ∀ i ∈ D₀, C i) :
    Null R (D₀.disjSum E) x ↔ Null S (D₀.disjSum E) x := by
  refine and_congr_right fun p => forall_congr' fun j =>
    forall_congr' fun g => ?_
  have u : active C E j := by
    cases j with
    | inl i => exact y i (by simpa using g)
    | inr i => exact (show i ∈ E by simpa using g)
  change (R *ᵥ x) j = 0 ↔ (S *ᵥ x) j = 0
  rw [e.mv y p u]

theorem EqualOn.line (e : EqualOn (active C E) R S) (y : ∀ i ∈ D₀, C i)
    (u : OneLine S E D₀) : OneLine R E D₀ := by
  obtain ⟨x,p,v,z⟩ := u
  exact ⟨x,(e.kernel y).mpr p,v,fun t j => z t ((e.kernel y).mp j)⟩

def read (C : Fin m → Prop) (R : Grid (Fin m) (Fin n) K)
    (D₀ : Finset (Fin m)) (x : Fin m ⊕ Fin n → K) : Fin m → K := by
  classical
  exact fun i => if C i then readout R D₀ x i else 0

theorem Shadow.read (g : Shadow C E G G' A) (y : ∀ i ∈ D₀, C i)
    (p : Supp (D₀.disjSum E) x) :
    Trial.read C (Pending.decode G) D₀ x = readout (Pending.decode G') D₀ x := by
  ext i
  by_cases t : C i
  · simp only [Trial.read,if_pos t,readout,g.same.mv y p (j:=inl i) t]
  have e : i ∉ D₀ := fun m => t (y _ m)
  have a := g.free (inl i) t
  simp [Trial.read,t,readout,e,mulVec,dotProduct,a]

theorem Shadow.one (g : Shadow C E G G' (turn K {h} * A)) (y : ∀ i ∈ D₀, C i)
    (v : Iso A) (q : Shows (A * graph D₀ 0) J₀) (a : Single h J₀ b) :
    OneLine (Pending.decode G) E D₀ :=
  g.same.line y (Frontier.Trial.line ⟨v,g.pull,q,a⟩)

theorem Shadow.nonzero (g : Shadow C E G G' (turn K {h} * A)) (y : ∀ i ∈ D₀, C i)
    (v : Iso A) (q : Shows (A * graph D₀ 0) J₀) (a : Single h J₀ b)
    (n : Null (Pending.decode G) (D₀.disjSum E) x) (d : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ A *ᵥ extract (Pending.decode G') x =
      c • primitive (A * graph D₀ 0) h J₀ b :=
  Frontier.Trial.nonzero_scale ⟨v,g.pull,q,a⟩ ((g.same.kernel y).mp n) d

theorem Shadow.direct {U T : Polar.Change (Fin m) K} {M : Sq K m}
    (g : Shadow C E G G' (turn K {h} * A)) (y : ∀ i ∈ D₀, C i)
    (v : Iso A) (q : Shows (A * graph D₀ 0) J₀) (a : Single h J₀ b)
    (u : Iso U) (t : Iso T) (p : Projects T M) (e : U * A = T * turn K D₀)
    (n : Null (Pending.decode G) (D₀.disjSum E) x) (d : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (M⁻¹)ᵀ *ᵥ Trial.read C (Pending.decode G) D₀ x =
      c • zBlock (straight (A * graph D₀ 0) J₀ * U⁻¹) b := by
  rw [g.read y n.1]
  exact Frontier.Trial.read ⟨v,g.pull,q,a⟩ u t p e ((g.same.kernel y).mp n) d

end
end FastLDMI.Tier.Trial
