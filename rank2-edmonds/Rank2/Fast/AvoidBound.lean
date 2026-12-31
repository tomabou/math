import Rank2.Fast.Avoid

/-! A work and polynomial height bound independent of the amount of
unused capacity in the alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

def allowance (c : ℕ) := 4*(c+1)

structure Pad (c : ℕ) where
  n : ℕ
  m : ℕ
  N : ℕ
  b : ℕ
  h : ℕ
  hm : m ≤ 2*width n
  hN : N ≤ allowance c*width n

theorem avoid_bits (P Q : ℕ[X]) (c : ℕ) :
    ∃ R : ℕ[X], ∀ (n m N : ℕ), m ≤ 2*width n → N ≤ allowance c*width n →
      ∀ b h, avoidH P Q b N m c h ≤ R.eval (b+n+h) := by
  let L := fun a : Pad c => a.b+a.n+a.h
  have hn : Poly L Pad.n := Poly.basic fun _ => by unfold L; omega
  have hb : Poly L Pad.b := Poly.basic fun _ => by unfold L; omega
  have hh : Poly L Pad.h := Poly.basic fun _ => by unfold L; omega
  have pw := (Poly.const _ 1).add hn
  have h₂ := Poly.const L 2
  have hm : Poly L Pad.m := (h₂.mul pw).mono Pad.hm
  have hN : Poly L Pad.N := ((Poly.const _ (allowance c)).mul pw).mono Pad.hN
  have ht := (tree_poly (c+1) hm (hh.add h₂)).add h₂
  have hp := Poly.eval P ((hb.add ((Poly.const _ (c+1)).mul hm)).add ht)
  have hq := Poly.eval Q ((hb.add hN).add (hb.add ht))
  obtain ⟨R,hR⟩ := ((h₂.add hp).add ht).add hq
  exact ⟨R,fun n m N hm hN b h => hR ⟨n,m,N,b,h,hm,hN⟩⟩

theorem bound_scale {C s : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hm : m ≤ c*n)
    (hw : (w:ℝ) ≤ C*(m:ℝ)^s) : (w:ℝ) ≤ C*(c:ℝ)^s*(n:ℝ)^s :=
  mul_scale (hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hs) hC))

def avoidC (c : ℕ) (D V s : ℝ) :=
  2*(rowW c:ℝ)+D*2^s+V*(allowance c:ℝ)^s+12*allowance c+3

theorem avoid_work {D V s : ℝ} {N : ℕ} (hs : 1 ≤ s) (hD : 0 < D) (hV : 0 < V)
    (hm : m ≤ 2*width n) (hN : N ≤ allowance c*width n)
    (hw : (w:ℝ) ≤ D*(m:ℝ)^s) (hv : (v:ℝ) ≤ V*(N:ℝ)^s) :
    (avoidW c m N w v:ℝ) ≤ avoidC c D V s*(width n:ℝ)^s := by
  have hi : (1:ℝ) ≤ width n := by exact_mod_cast (show 1 ≤ width n by unfold width; omega)
  have hh := growing hs (show 0 < width n by unfold width; omega)
  have hm' : (m:ℝ) ≤ 2*(width n:ℝ) := by exact_mod_cast hm
  have h₁ := mul_le_mul_of_nonneg_right (hm'.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
    (Nat.cast_nonneg (α := ℝ) (rowW c))
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr hN)
  rw [Nat.cast_mul] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have hu := bound_scale (by linarith : 0 ≤ s) hD.le hm hw
  have ht := bound_scale (by linarith : 0 ≤ s) hV.le hN hv
  unfold avoidW avoidC
  push_cast at hu ⊢
  linarith only [h₁,h₃,hu,ht,hi,hh]

theorem avoidance (c : ℕ) (hε : 0 < ε) : AvoidSpeed c ε := by
  obtain ⟨a,D,P,hD,hf⟩ := family hε
  obtain ⟨l,V,Q,hV,he⟩ := multipoint hε
  have hs : 1 < 1+ε := by linarith
  obtain ⟨U,hU,hu⟩ := towers hs hD (Nat.succ_pos c)
  obtain ⟨R,hR⟩ := avoid_bits P Q c
  refine ⟨a+l+allowance c,avoidC c U V (1+ε),R,by unfold avoidC; positivity,?_⟩
  intro d n hd
  have hi : 0 < width n := by unfold width; omega
  have hlo := (Nat.le_mul_of_pos_right _ hi).trans hd
  obtain ⟨m,hm,hlm,hhm⟩ := pad (width n) hi
  obtain ⟨N,hN,hlN,hhN⟩ := pad ((c+1)*m) (Nat.mul_pos (Nat.succ_pos _) hm.pos)
  have hN' : N ≤ allowance c*width n := hhN.trans
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (c+1) hhm)).trans_eq (by unfold allowance; ring))
  have hNd : N ≤ d := hN'.trans ((Nat.mul_le_mul_right _ (by omega : allowance c ≤
    a+l+allowance c)).trans hd)
  obtain ⟨p,w,hp,hw⟩ := hu _ P (hf d (by omega)) m hm
  obtain ⟨e,v,hev,hv⟩ := he d N (by omega) hN
  refine ⟨_,_,avoid_ok hm hN.pos hNd hlN (by unfold width at hlm; omega : n ≤ m)
    hp hev (hR n m N hhm hN'),avoid_work hs.le hU hV hhm hN' hw hv⟩

end Rank2.Fast

