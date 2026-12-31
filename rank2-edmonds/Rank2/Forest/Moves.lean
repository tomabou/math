import Rank2.Forest.ExteriorGrid
import Rank2.Forest.Mark
import Rank2.Forest.State

/-! The three types of progress directly from the measured tables.
Grid points for a trial are specified by at most two indices and values.
The pivot equation proves strict increase for a first-table move. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer Pencil

variable {m n p d r : ℕ} {K J I H : Type} [Field K] [Fintype J] [Fintype H]
    {F : Atlas m H} {C S : Mid m K} {R : Matrix (Line m) J K}
    {v : Matrix J Unit K} {L : Matrix I (Line m) K}
    {D : Support m} {t : Fin m → K} {grid : Fin d → K} {i : I}

theorem witness_entry (hn : pickRow L i * S * (R*v) ≠ 0) :
    ∃ j, (L * S * R) i j ≠ 0 := by
  by_contra! he
  apply hn
  rw [← pickRow_mul,← Matrix.mul_assoc]
  ext u k
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : (pickRow (L*S) i * R) u j = 0 := he j
  rw [h,zero_mul]

theorem SmallWitness.entry (h : SmallWitness D (pickRow L i) C R t)
    (hg : Function.Injective grid) (hd : 5 < d) :
    ∃ j k, D j = true ∧ D k = true ∧
      ∃ c : Fin m → Fin d, ∃ S,
        Resolves C (scales (deltaPoint (pairMask j k) t (grid ∘ c))) S ∧
          ∃ l, (L*S*R) i l ≠ 0 := by
  obtain ⟨j,k,hj,hk,u,hu⟩ := h
  obtain ⟨c,hc,hn⟩ := witness_grid hu hg hd
  exact ⟨j,k,hj,hk,c,_,of_regular hc,witness_entry hn⟩

namespace Atlas

theorem Valid.gain (h : F.Valid C (R*v) R) (t : Fin m → K)
    (hg : Function.Injective grid) (hd : 5 < d)
    (hf : L * F.Q C (R*v) ≠ 0) :
    ∃ j k, F.active j = true ∧ F.active k = true ∧
      ∃ c : Fin m → Fin d, ∃ S,
        Resolves C (scales (deltaPoint (pairMask j k) t (grid ∘ c))) S ∧
          L*S*R ≠ 0 := by
  have he : ∃ i q, (L * F.Q C (R*v)) i q ≠ 0 := by
    by_contra! h'
    exact hf (Matrix.ext h')
  obtain ⟨i,q,hq⟩ := he
  obtain ⟨j,k,hj,hk,c,S,hs,l,hl⟩ := (h.first t hq).entry hg hd
  exact ⟨j,k,hj,hk,c,S,hs,fun e => hl (by rw [e]; rfl)⟩

theorem Valid.activate (h : F.Valid C (R*v) R)
    (t : Fin m → K) (hg : Function.Injective grid) (hd : 5 < d)
    {i : Fin m} (hi : (F.tested C (R*v)).blocked i = true) :
    F.active i = false ∧
    ∃ j k, F.active j = true ∧ F.active k = true ∧
      ∃ c : Fin m → Fin d, ∃ S,
        Resolves C (scales (deltaPoint (pairMask j k) t (grid ∘ c))) S ∧
          ∃ l u, moveR C S R (i,l) u ≠ 0 := by
  obtain ⟨hi',l,q,hq⟩ := marked_entry hi
  obtain ⟨j,k,hj,hk,c,S,hs,u,hu⟩ := (h.second t hq).entry hg hd
  refine ⟨hi',j,k,hj,hk,c,S,hs,l,u,?_⟩
  rw [moveR,Matrix.add_apply,h.zeroRight i hi',zero_add]
  exact hu

theorem Valid.exterior (h : F.Valid C (R*v) R) (t : Fin m → K)
    (hg : Function.Injective grid) (hd : 14 < d) (p : F.Chosen)
    (hself : ∀ r, F.set p r = true → ¬Forest.Witness C (actual R) r r)
    (he : F.exteriorTable C (R*v) p ≠ 0) :
    ∃ i j, F.active i = true ∧ F.active j = true ∧ F.set p j = false ∧
      ∃ s r, F.set p s = true ∧ F.set p r = true ∧ (F.tree p).Side s r ∧
      ∃ c : Fin m → Fin d, ∃ S,
        Resolves C (scales (deltaPoint (pairMask i s) t (grid ∘ c))) S ∧
          Exterior (advance C S) (actual (moveR C S R)) r j := by
  have hf : ∃ r q, F.exteriorTable C (R*v) p r q ≠ 0 := by
    by_contra! hn
    exact he (Matrix.ext hn)
  obtain ⟨r,q,hr⟩ := hf
  obtain ⟨i,j,hi,hj,u,l,htr⟩ := h.third_progress t hg (by omega) p hself hr
  rcases htr with ⟨hb,hx⟩|⟨hb,hx⟩
  · exact ⟨j,i,hj,hi,hb,hx.onGrid hg hd⟩
  · exact ⟨i,j,hi,hj,hb,hx.onGrid hg hd⟩

end Atlas

theorem State.gain {R : Matrix (Line m) (Fin p) K} {L : Matrix (Fin n) (Line m) K}
    {a : Data n p m K} {s : Support m} {v : Matrix (Fin p) Unit K}
    (hs : State a s t r L C R) (h : F.Valid C (R*v) R)
    (hg : Function.Injective grid) (hd : 5 < d)
    (hf : L * F.Q C (R*v) ≠ 0) :
    ∃ j k, F.active j = true ∧ F.active k = true ∧
      ∃ c : Fin m → Fin d,
        r < Pencil.numeric a s (t + deltaPoint (pairMask j k) t (grid ∘ c)) := by
  obtain ⟨j,k,hj,hk,c,S,hr,he⟩ := h.gain t hg hd hf
  exact ⟨j,k,hj,hk,c,hs.increase hr he⟩

end Rank2.Forest
