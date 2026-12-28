import GMP.Mutual.Authorized

/-!
# A private entrance following an occupied prefix
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

theorem within_atom (read : h.Readable J.val B.proposal y) :
    h.Within J.val B.proposal (atom y) := by
  intro x nz
  obtain rfl : y = x := by simpa [atom] using nz
  exact h.in_cluster (h.peak J).1 (h.read_input read).1 (h.read_input read).2

theorem following_within (J : h.Peak) (p : ℕ) :
    h.Within J.val B.proposal (B.following J p) := by
  intro x nz
  unfold following at nz
  split at nz
  · split at nz
    next yes => exact yes.2
    contradiction
  contradiction

theorem following_value (run : Change.Lineage G.matrix s t h.code) (busy : 0 < B.count (inl J))
    (v : h.Legal J.val B.proposal f C) :
    B.following J (B.count (inl J)) ⬝ᵥ h.majorPart C = C (B.anchor J busy) := by
  rw [h.recover run (h.carrier_inside v.inside) v.killed
    (h.label_nonzero run (B.scanned_anchor busy).2.1),dotProduct_comm]
  apply sum_congr rfl
  intro x _
  by_cases off : h.majorPart C x = 0
  · rw [off,zero_mul,zero_mul]
  have m : x ∈ B.localPositions J := B.cluster_area v.inside _ off
  rw [following,dite_eq_left busy,ite_eq_left ⟨rfl,m⟩]

theorem spent_age (J : h.Peak) :
    h.age (h.inlet (inl J) (B.count (inl J)+1)) = 2*k+1-B.height J := by
  change 2*k+1-(h.birth (inl J) + (B.count (inl J)+1-1)) = _
  rw [h.peak_birth,Nat.add_sub_cancel]
  rfl

theorem spent_version (run : Change.Lineage G.matrix s t h.code)
    (busy : 0 < B.count (inl J)) (low : B.height J < k+1)
    (read : h.Readable J.val B.proposal y) :
    B.Version (h.inlet (inl J) (B.count (inl J)+1)) (some J) (atom y) := by
  have inside := (h.peak J).1.1
  have day : h.day J.val < 2*k+1 := by
    rw [day,(h.frame.date.records J.val inside).1]
    have prev := h.past _ (h.frame.date.member inside)
    omega
  have gt : h.target J.val B.proposal < h.age (h.inlet (inl J) (B.count (inl J)+1)) := by
    rw [B.spent_age,← B.height_target]
    omega
  apply B.make_version ((B.busy_used busy).trans gt)
    (B.following_within _ _) (B.within_atom read)
  intro C v
  have price : h.day J.val < h.target J.val B.proposal +
      h.age (h.inlet (inl J) (B.count (inl J)+1)) := by
    rw [B.spent_age,← B.height_target]
    omega
  have on : h.projected J.val B.proposal (B.anchor J busy) ≠ 0 :=
    (h.visible_iff.mp (B.head_visible busy)).1
  rw [test_atom,majorPart,ite_eq_left read.real]
  change _ = B.following J (B.count (inl J)) ⬝ᵥ h.majorPart C
  rw [B.following_value run busy v]
  exact (h.read_single B.lit.lit (h.peak J).1 read gt price v on).symm

end Bag
end GMP.Panels.FrozenChart
