import Rank2.Forest.ExposureGrid
import Rank2.Internal.PlainStep

/-! Sequential specialization of one coordinate. A fixed-size
batch of probes preserves every property still attainable on the
remaining coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {J : Finset (Fin m)} {w : Fin m → K} {s : Slot m}


open Internal.Bridge (spike spike_apply)
variable {z : Universe m → K} {c : K}

def Can (a : Left m K) (C : Mid m K) (b : Right m K)
    (J : Finset (Fin m)) (s : Slot m) :=
  ∃ w : Fin m → K, covers J w ∧ Slot.test a C b w s ≠ 0

theorem test_zero (s : Slot m) :
    Slot.test a C b 0 s ≠ 0 ↔ Slot.read a C b s ≠ 0 := by
  rw [Slot.test_iff (Plain.scaled_zero C)]
  simp [moveL,advance,moveR]

theorem Can.init (h : Slot.read a C b s ≠ 0) : Can a C b J s :=
  ⟨0,fun _ _ => rfl,(test_zero _).mpr h⟩

theorem Can.done (h : Can a C b ∅ s) : Slot.read a C b s ≠ 0 := by
  obtain ⟨w,hw,h⟩ := h
  have : w = 0 := funext fun i => hw i (by simp)
  subst w
  exact (test_zero _).mp h

theorem Can.grid (h : Can a C b J s) (hz : Function.Injective z) :
    ∃ σ, Slot.test a C b (mesh J z σ) s ≠ 0 := by
  obtain ⟨w,hw,h⟩ := h
  exact descend (RingHom.id K) hz hw h

def Passes (a : Left m K) (C : Mid m K) (b : Right m K)
    (J : Finset (Fin m)) (z : Universe m → K) (k : Fin m) (c : K) :=
  ∀ (s : Slot m) (σ : Pattern m) (t : K),
    Slot.test a C b (Function.update (mesh J z σ) k t) s ≠ 0 →
      Slot.test a C b (Function.update (mesh J z σ) k c) s ≠ 0

theorem mesh_insert (k : Fin m) (J : Finset (Fin m)) (z : Universe m → K) (σ : Pattern m) :
    mesh (insert k J) z σ = Function.update (mesh J z σ) k (z (σ k)) := by
  funext i
  by_cases e : i = k <;> simp [e,mesh]

theorem mesh_update (hk : k ∉ J) (σ : Pattern m) (c : K) :
    Function.update (mesh J z σ) k c = spike k c + mesh J z σ := by
  funext i
  by_cases e : i = k <;> simp [e,mesh,hk,spike_apply]

theorem Passes.remains (h : Passes a C b J z k c) (hz : Function.Injective z)
    (hk : k ∉ J) (hr : Resolves C (scales (spike k c)) S)
    (hs : Can a C b (insert k J) s) :
    Can (moveL C S a) (advance C S) (moveR C S b) J s := by
  obtain ⟨σ,hσ⟩ := hs.grid hz
  rw [mesh_insert] at hσ
  have he := h _ _ _ hσ
  rw [mesh_update hk] at he
  have ht := Slot.regular_of_test he
  rw [scales_add] at ht
  have hv := of_regular (after_regular hr ht)
  have hh := hr.compose hv
  rw [←scales_add] at hh
  rw [Slot.test_iff hh] at he
  refine ⟨mesh J z σ,fun i hi => by simp [mesh,hi],?_⟩
  rw [Slot.test_iff hv,moveL_compose,advance_compose,moveR_compose]
  exact he

end Rank2.Expose

