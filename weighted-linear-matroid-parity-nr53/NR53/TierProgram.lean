import NR53.TierRoot

/-! W.7. All four ordinary routines including root materialization, uniform in the raw dimensions and the selected width. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {k : ℕ} {I : Type*}

open Ordinary.Route
namespace Loom
variable [DecidableEq F] {δ : ℝ} {x : Loom F} {L : ℕ} {y : Answer}

variable (x : I → Loom F) (p : ∀ i, 0 < (x i).r)
include p

theorem enter {T : I → ℝ}
    (h : ∀ i, ((x i).r:ℝ)*spanSize (x i).baseInput ≤ T i) :
    Paid F x (fun i => entry (x i).state) T := by
  have u (i : I) : 1 ≤ ((x i).r:ℝ) := by exact_mod_cast p i
  have a (i : I) : (x i).r ≤ spanSize (x i).baseInput := Nat.le_add_right _ _
  have b (i : I) : (2*(x i).p:ℕ) ≤ spanSize (x i).baseInput := Nat.le_add_left _ _
  have q (i) : (spanSize (x i).baseInput:ℝ) ≤ T i :=
    (le_mul_of_one_le_left (by positivity) (u i)).trans (h i)
  have r (i) := (Nat.cast_le.mpr (a i)).trans (q i)
  exact prepared x (fun i => (u i).trans (r i)) (fun i =>
    ⟨r i,(Nat.cast_le.mpr (b i)).trans (q i),
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b i)) (Nat.cast_nonneg _)).trans (h i)⟩)

variable (m N : I → ℕ) (a : ∀ i, (x i).r ≤ m i)
  (b : ∀ i, spanSize (x i).baseInput ≤ N i) (h : 0 < δ)
include a b h

theorem paid_upper (L : I → ℕ) (c : ∀ i, (L i:ℝ) ≤ k*(m i:ℝ)^((2:ℝ)/3)) :
    Paid F (fun i => (x i,L i)) (fun i => (x i).upper (L i))
      (fun i => upperTime δ (m i) (N i)) := by
  have t := upper_paid h (fun i => (x i).baseInput) (fun i => (x i).start)
    L m N (fun i => valid _ (x i).sized) p a b c
  have z := enter x p (T:=fun i => upperTime δ (m i) (N i))
    (fun i => room (x := (x i).baseInput) h.le (p i) (a i) (b i) (by norm_num : (1:ℝ) ≤ 4/3))
  exact ((Paid.input.fst.seq z).pair Paid.input.snd).seq t

theorem paid_middle (L : I → ℕ) (c : ∀ i, (L i:ℝ) ≤ k*(m i:ℝ)^((2:ℝ)/3)) :
    Paid F (fun i => (x i,L i)) (fun i => (x i).middle (L i))
      (fun i => middleTime δ (m i) (N i) ((x i).profit ((x i).middle (L i)))) := by
  have t := middle_paid h (fun i => (x i).baseInput) (fun i => (x i).start)
    L m N (fun i => valid _ (x i).sized) p a b c
  have z := enter x p (fun i => middle_room (x := (x i).baseInput) h.le (p i) (a i) (b i)
    ((x i).profit ((x i).middle (L i))))
  exact ((Paid.input.fst.seq z).pair Paid.input.snd).seq t

theorem paid_bottom :
    Paid F x (fun i => (x i).bottom)
      (fun i => lowerTime δ (m i) (N i) ((x i).profit (x i).bottom)) := by
  let e : I → Entry F := fun i => ⟨(x i).state,valid _ (x i).sized,p i⟩
  have z := enter x p (fun i => lower_room (x := (x i).baseInput) h.le (p i) (a i) (b i) (Bottom.gain (e i)))
  have g := z.fst.seq (bottom_paid h e m N a b)
  have w : (fun i => (x i).bottom) = fun i => Bottom.run (e i) := by
    funext i
    rw [bottom,dite_eq_left (p i)]
  change Paid F x (fun i => (x i).bottom)
    (fun i => lowerTime δ (m i) (N i) ((x i).profit ((fun j => (x j).bottom) i)))
  simp_rw [show ∀ i, (x i).bottom = Bottom.run (e i) from fun i => congrFun w i]
  exact g

theorem paid_full :
    Paid F x (fun i => (x i).rapid) (fun i => phaseTime δ (m i) (N i)) :=
  (paid_rapid h x p).mono fun i => inflate (x := (x i).baseInput) h.le (p i) (a i) (b i) (by norm_num)

end Loom

end NR53.Rack
