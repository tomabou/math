import Rank2.Forest.ExposureAxis
import Rank2.Internal.Guard

/-! A nonzero extension-field value can be realized on a fixed
ground-field grid. This proof bounds each coordinate degree by
the costed one-variable expression for that coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {J : Finset (Fin m)} {w : Fin m → K} {s : Slot m}


abbrev Universe (m : ℕ) := Fin (Axis.degree m + 1)
abbrev Pattern (m : ℕ) := Fin m → Universe m

def covers (J : Finset (Fin m)) (w : Fin m → K) := ∀ i ∉ J, w i = 0

def mesh (J : Finset (Fin m)) (z : Universe m → K) (σ : Pattern m) : Fin m → K :=
  fun i => if i ∈ J then z (σ i) else 0

variable {z : Universe m → K}

theorem change_entry (hz : Function.Injective z) (k : Fin m)
    (h : Slot.test a C b w s ≠ 0) :
    ∃ p, Slot.test a C b (Function.update w k (z p)) s ≠ 0 := by
  let M := Surface.shape 0 a C b
  let p := Axis.code k s
  have hd := (p.degree_le (w,M)).trans (Nat.le_of_lt_succ (Axis.bound k s))
  have he : Polynomial.eval (w k) (p.interpreted (w,M)) ≠ 0 := by
    change (Axis.code k s).atValue (w,M) (w k) ≠ 0
    rw [Axis.at_code,Function.update_eq_self]
    exact h
  obtain ⟨u,hu⟩ := (Guard.of_sample hd he).choose hz (Nat.lt_succ_self _)
  refine ⟨u,?_⟩
  change (Axis.code k s).atValue (w,M) (z u) ≠ 0 at hu
  rw [Axis.at_code] at hu
  exact hu

theorem on_grid (hz : Function.Injective z) (h : Slot.test a C b w s ≠ 0)
    (J : Finset (Fin m)) :
    ∃ σ : Pattern m, Slot.test a C b (fun i => if i ∈ J then z (σ i) else w i) s ≠ 0 := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simpa using h⟩
  | @insert k J hk ih =>
    obtain ⟨σ,hσ⟩ := ih
    obtain ⟨p,hp⟩ := change_entry hz k hσ
    refine ⟨Function.update σ k p,?_⟩
    have he : (fun i => if i ∈ insert k J then z (Function.update σ k p i) else w i) =
        Function.update (fun i => if i ∈ J then z (σ i) else w i) k (z p) := by
      funext i
      by_cases e : i = k <;> simp [e]
    rwa [he]

theorem descend (f : K →+* L) (hz : Function.Injective z)
    {x : Fin m → L} (hx : covers J x)
    (h : Slot.test (a.map f) (C.map f) (b.map f) x s ≠ 0) :
    ∃ σ, Slot.test a C b (mesh J z σ) s ≠ 0 := by
  obtain ⟨σ,hσ⟩ := on_grid (f.injective.comp hz) h J
  have he : (fun i => if i ∈ J then (f ∘ z) (σ i) else x i) = f ∘ mesh J z σ := by
    funext i
    by_cases hi : i ∈ J
    · simp [mesh,hi]
    · simp [mesh,hi,hx i hi]
  rw [he,←Slot.test_map] at hσ
  exact ⟨σ,(map_ne_zero_iff f f.injective).mp hσ⟩

end Rank2.Expose

