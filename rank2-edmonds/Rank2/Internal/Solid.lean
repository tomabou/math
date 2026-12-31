import Rank2.Internal.Sufficient

/-! A restriction of the two-port response must be scalar at all
points where both the original and the two-port charts are regular.
This convention eliminates an extra line search after lifting. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike spike_apply)
open Polynomial

variable {m n d : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D F G : Frames m K} {h x y ρ : Fin m → K} {p t : K} {A S C R : Mid m K}
    {a : Left m K} {b : Right m K} {U V : Set (Fin m)} {P : K → Prop}

def Many (K : Type) := ∃ z : Fin 8 → K, Function.Injective z

omit [Field K] in
theorem many {z : Fin d → K} (hz : Function.Injective z) (hd : 8 ≤ d) : Many K :=
  ⟨z ∘ Fin.castLE hd,hz.comp (Fin.castLE_injective hd)⟩

theorem Many.take (hm : Many K) (hp : Guard P n) (hn : n < 8) : ∃ x, P x := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨i,hi⟩ := hp.choose hz hn
  exact ⟨z i,hi⟩

theorem skip (a : K) : Guard (fun t => t ≠ a) 1 := by
  refine ⟨X-C a,natDegree_sub_le .. |>.trans (by simp),?_,fun t ht => ?_⟩
  · exact X_sub_C_ne_zero a
  · simpa [sub_eq_zero] using ht

theorem Many.three (hm : Many K) (hp : Guard P n) (hn : n ≤ 5) :
    ∃ a b c : K, P a ∧ P b ∧ P c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a,ha⟩ := hm.take hp (by omega)
  obtain ⟨b,hb,hba⟩ := hm.take (hp.band (skip a)) (by omega)
  obtain ⟨c,⟨hc,hca⟩,hcb⟩ := hm.take ((hp.band (skip a)).band (skip b)) (by omega)
  exact ⟨a,b,c,ha,hb,hc,Ne.symm hba,Ne.symm hcb,Ne.symm hca⟩

theorem pole (C : Mid m K) (x : Fin m → K) (k : Fin m) (h : regular C (scales x)) :
    Guard (fun t => regular C (scales (Function.update x k t))) 2 := by
  have ht : eval (x k) (Bridge.denominator C k x) ≠ 0 :=
    Bridge.den_regular.mpr (by simpa using h)
  exact (Guard.of_sample (Bridge.den_bound ..) ht).imp fun _ => Bridge.den_regular.mp

theorem zero_pole (C : Mid m K) (k : Fin m) :
    Guard (fun t => regular C (scales (spike k t))) 2 :=
  pole C 0 k (by simp [regular,Bridge.scale_zero])

theorem ratio_guard (c : K) : Guard (fun t => 1-t*c ≠ 0) 1 := by
  have h : (1-X*Polynomial.C c).natDegree ≤ 1 := by
    apply (natDegree_sub_le ..).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simp))
  exact (Guard.of_sample h (x := 0) (by simp)).imp fun _ he => by simpa only [eval_sub,eval_mul,eval_C,eval_X,eval_one] using he

theorem ratio_ne {a b : K} (ha : 1-a*p ≠ 0) (hb : 1-b*p ≠ 0) (hne : a ≠ b) :
    ratio a p ≠ ratio b p := by
  intro he
  have hd := (div_eq_div_iff ha hb).mp he
  apply hne
  linear_combination hd

def Inside (V : Set (Fin m)) (x : Fin m → K) := ∀ i, i ∉ V → x i = 0

theorem Inside.add (hx : Inside V x) (hy : Inside V y) : Inside V (x+y) :=
  fun i hi => by simp [hx i hi,hy i hi]

theorem Inside.mono (hx : Inside U x) (hs : U ⊆ V) : Inside V x :=
  fun i hi => hx i (fun h => hi (hs h))

theorem inside_spike (hi : i ∈ V) (t : K) : Inside V (spike i t) := by
  intro j hj; rw [spike_apply,ite_eq_right (by rintro rfl; contradiction)]

def Solid (A C : Mid m K) (ρ : Fin m → K) (k : Fin m) (V : Set (Fin m)) :=
  ∀ y : Fin m → K, Inside V y → regular C (scales (amp y ρ)) →
    ∀ S : Mid m K, Resolves A (scales y) S → Pure (block (advance A S) k k)

theorem Solid.mono (h : Solid A C ρ k V) (hu : U ⊆ V) : Solid A C ρ k U :=
  fun _ hx => h _ (hx.mono hu)

theorem Solid.pure (h : Solid A C ρ k V) : Pure (block A k k) := by
  have ht := h 0 (fun _ _ => rfl) (by rw [show amp 0 ρ = 0 by funext i; simp [amp],Bridge.scale_zero];simp [regular])
    0 (by rw [Bridge.scale_zero]; exact Transfer.zero _)
  simpa [advance] using ht

theorem amp_add (x y ρ : Fin m → K) : amp (x+y) ρ = amp x ρ + amp y ρ := by
  funext i; simp [amp,mul_add]

theorem amp_spike (t : K) (i : Fin m) (ρ : Fin m → K) :
    amp (spike i t) ρ = spike i (ρ i*t) := by
  funext j; by_cases h : j = i <;> simp [amp,spike_apply,h]

theorem Solid.shift (h : Solid A C ρ k V) (hx : Inside V x)
    (hr : Resolves C (scales (amp x ρ)) R) (hs : Resolves A (scales x) S) :
    Solid (advance A S) (advance C R) ρ k V := by
  intro y hy hp Q hq
  have ha := hs.compose hq
  have hc := (hr.compose (of_regular hp)).regular
  rw [← scales_add] at ha
  rw [← scales_add,← amp_add] at hc
  rw [advance_compose]
  exact h _ (hx.add hy) hc _ ha

theorem amp_regular_iff : regular C (scales (amp x ρ)) ↔ regular (C*scales ρ) (scales x) := by
  rw [regular,regular,amp_scale,Matrix.mul_assoc]

def Valid (A C : Mid m K) (ρ : Fin m → K) (i : Fin m) (t : K) :=
  regular A (scales (spike i t)) ∧ regular C (scales (amp (spike i t) ρ))

theorem admissible (A C : Mid m K) (ρ : Fin m → K) (i : Fin m) :
    Guard (Valid A C ρ i) 4 :=
  ((zero_pole A i).band (zero_pole (C*scales ρ) i)).imp
    (fun _ ht => ⟨ht.1,amp_regular_iff.mpr ht.2⟩)

theorem Many.moves (hm : Many K) (A C : Mid m K) (ρ : Fin m → K) (i : Fin m) :
    ∃ t s : K, t ≠ 0 ∧ s ≠ 0 ∧ t ≠ s ∧ Valid A C ρ i t ∧ Valid A C ρ i s := by
  obtain ⟨a,b,_,⟨ha,ha'⟩,⟨hb,hb'⟩,_,hab,_⟩ :=
    hm.three ((admissible A C ρ i).band (skip 0)) (by decide)
  exact ⟨a,b,ha',hb',hab,ha,hb⟩

end Rank2.Internal.Star
