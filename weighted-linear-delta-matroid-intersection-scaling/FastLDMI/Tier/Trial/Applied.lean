import FastLDMI.Tier.Trial.Answer

/-! # Applying the internal contacts of physical leaves before the pivot -/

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

variable {D₀ J₀ : Finset (Fin m)} {b h : Fin m}
  {Y₀ : Rect K k (GridSize m k)} {W₀ : Rect K k m}

variable {S₀ T₀ B₀ C₀ ε : ℝ} {g : Kernels} {N M₀ u₀ : ℕ}


def overlay (G : Sq K (m+n)) (B : Sq K m) :=
  G + (Frontier.pad (Fin n) (-B)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem overlay_decode (G : Sq K (m+n)) (B : Sq K m) :
    Pending.decode (overlay G B) = Pending.decode G + Frontier.pad (Fin n) (-B) := by
  ext; simp [overlay,Pending.decode]

structure Applied (e : V ≃ Fin m) (F : Jobs V K k) (X : Square K m k)
    (i : Fin k) (A : Polar.Change (Fin m) K) : Prop where
  iso : Iso A
  shadow : ∃ T, Shadow (Trial.region e (F i)) (ticket F i) X T
    (turn K {e (F i).item.hub} * A)

theorem Shadow.contact (w : Shadow C E G G' A) (a : Alt B) :
    Shadow C E (overlay G B) (overlay G' (clip C B)) (A * slide (clip C B)) := by
  refine ⟨?_,?_,?_⟩
  · rw [overlay_decode]
    exact w.pull.contact (clip_alt C a)
  · unfold FreeOff
    rw [overlay_decode]
    apply w.free.add
    apply padded
    apply Supported.minus
    intro i j n
    by_contra t
    exact n (if_neg t)
  rw [overlay_decode,overlay_decode]
  intro i j p q
  rw [Matrix.add_apply,Matrix.add_apply,w.same _ _ p q]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change _ + (-B i j) = _ + (-clip C B i j)
      rw [show clip C B i j = B i j from if_pos ⟨p,q⟩]
    | inr => rfl
  | inr =>
    cases j <;> rfl

omit [Fintype V] in
theorem Ready.add (w : Trial.Ready e F G₀ i₀ G₁) (a : Alt B) :
    Applied e F (overlay G₀ B) i₀
      (tested e F i₀ G₁ * slide (clip (Trial.region e (F i₀)) B)) := by
  obtain ⟨T,y⟩ := w.shadow
  refine ⟨w.iso.mul (slide_iso (clip_alt _ a)),overlay T (clip (Trial.region e (F i₀)) B),?_⟩
  rw [←Matrix.mul_assoc]
  exact y.contact a

omit [Fintype V] in
theorem Applied.kernel (w : Applied e F G₀ i₀ A)
    (p : ∀ j ∈ D₀, e.symm j ∈ (F i₀).item.scope)
    (q : Shows (A * graph D₀ 0) J₀) (a : Single (e (F i₀).item.hub) J₀ h) :
    OneLine (Pending.decode G₀) (ticket F i₀) D₀ := by
  obtain ⟨_,v⟩ := w.shadow
  exact v.one p w.iso q a

omit [Fintype V] in
theorem Applied.nonzero (w : Applied e F G₀ i₀ A) (a : Answers e F G₀ D₀ W₀) :
    W₀ i₀ ≠ 0 := by
  obtain ⟨_,v⟩ := w.shadow
  exact (a i₀).nonzero v (contained _ _ _)


end
end FastLDMI.Tier.Trial
