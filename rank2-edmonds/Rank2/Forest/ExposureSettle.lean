import Rank2.Forest.ExposureCan

/-! Accumulate the slot guarantees over the six motions, retaining
both the original and the current chart as possible sources of a
nonzero slot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {J : Finset (Fin m)} {w : Fin m → K} {s : Slot m}


open Internal.Bridge (spike)

def Into (a : Left m K) (C : Mid m K) (b : Right m K)
    (a' : Left m K) (C' : Mid m K) (b' : Right m K) (J : Finset (Fin m)) :=
  ∀ s, Can a C b Finset.univ s → Can a' C' b' J s

structure Settles (a : Left m K) (C : Mid m K) (b : Right m K)
    (a' : Left m K) (C' : Mid m K) (b' : Right m K) (J : Finset (Fin m)) : Prop where
  source : Into a C b a' C' b' J
  self : Into a' C' b' a' C' b' J

theorem Can.at_shift {S : Mid m L} {x : Fin m → L}
    (f : K →+* L) {z : Universe m → K} (hz : Function.Injective z)
    (hr : Resolves (C.map f) (scales x) S)
    (h : Slot.read (moveL (C.map f) S (a.map f)) (advance (C.map f) S)
          (moveR (C.map f) S (b.map f)) s ≠ 0) :
    Can a C b Finset.univ s := by
  obtain ⟨σ,hσ⟩ := descend (J := Finset.univ) f hz (fun _ e => False.elim (e (by simp)))
    ((Slot.test_iff hr _).mpr h)
  exact ⟨_,fun _ e => False.elim (e (by simp)),hσ⟩

theorem Can.before (hr : Resolves C (scales w) S)
    (h : Can (moveL C S a) (advance C S) (moveR C S b) Finset.univ s) :
    Can a C b Finset.univ s := by
  obtain ⟨y,_,hy⟩ := h
  have he := of_regular (Slot.regular_of_test hy)
  have hh := hr.compose he
  rw [←scales_add] at hh
  refine ⟨w+y,fun _ e => False.elim (e (by simp)),?_⟩
  rw [Slot.test_iff he,moveL_compose,advance_compose,moveR_compose] at hy
  exact (Slot.test_iff hh _).mpr hy

variable {a₀ : Left m K} {b₀ : Right m K} {C₀ : Mid m K}

theorem Settles.start : Settles a C b a C b Finset.univ :=
  ⟨fun _ => id,fun _ => id⟩

theorem Settles.step {z : Universe m → K} {c : K}
    (h : Settles a₀ C₀ b₀ a C b (insert k J))
    (hz : Function.Injective z) (hk : k ∉ J)
    (hp : Passes a C b J z k c) (hr : Resolves C (scales (spike k c)) S) :
    Settles a₀ C₀ b₀ (moveL C S a) (advance C S) (moveR C S b) J :=
  ⟨fun s hs => hp.remains hz hk hr (h.source s hs),
    fun s hs => hp.remains hz hk hr (h.self s (hs.before hr))⟩

theorem Settles.keep (h : Settles a₀ C₀ b₀ a C b ∅)
    (hs : Slot.read a₀ C₀ b₀ s ≠ 0) : Slot.read a C b s ≠ 0 :=
  (h.source _ (.init hs)).done

theorem Settles.shift {z : Universe m → K} (h : Settles a₀ C₀ b₀ a C b ∅)
    (hz : Function.Injective z) (f : K →+* L) {S : Mid m L} {x : Fin m → L}
    (hr : Resolves (C₀.map f) (scales x) S)
    (hs : Slot.read (moveL (C₀.map f) S (a₀.map f)) (advance (C₀.map f) S)
          (moveR (C₀.map f) S (b₀.map f)) s ≠ 0) : Slot.read a C b s ≠ 0 :=
  (h.source s (.at_shift f hz hr hs)).done

end Rank2.Expose

