import Rank2.Merge.Rebase

/-! Uniform tables for the work and peak of one recentering. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
open Elim
variable {M N G B W : ℕ} {D : ℝ}

def Family (c r : ℕ) (D e : ℝ) (P : ℕ[X]) :=
  ∀ (s u N M : ℕ), 0 < N → N ≤ M → Fintype.card (Block s c) ≤ N →
    Fintype.card (Slot u r) ≤ M →
    ∃ (p : Kit s c u r) (w : ℕ), (w:ℝ) ≤ D*M*(N:ℝ)^e ∧
      ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
        (a : Chart s c u r K) (y : Fin s → K),
      Low g h (Chart s c u r) a → Stage.Bounded g h y → Legal a.1 y →
        Cost g (rebase p) (a,y) (recenter a y) w (P.eval (h+M))

structure Sizes where
  M : ℕ
  N : ℕ
  h : ℕ
  le : N ≤ M

theorem kit_height (C G : ℕ) :
    ∃ P : ℕ[X], ∀ h M N, N ≤ M →
      rebaseH M N (C*N) (G*(4*N)) h ≤ P.eval (h+M) := by
  let L := fun i : Sizes => i.h+i.M
  have hh : Poly L Sizes.h := Poly.basic fun _ => by unfold L; omega
  have hm : Poly L Sizes.M := Poly.basic fun _ => by unfold L; omega
  have hn : Poly L Sizes.N := hm.mono Sizes.le
  have hb := (Poly.const L C).mul hn
  have hg := (Poly.const L G).mul ((Poly.const L 4).mul hn)
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have hx := (hh.add hh).add h₃
  have hv := hn.solve hg ((h₂.add (hm.product hb hh hx)).add h₃)
  have hl := hm.product hb hh (hm.product hb hx hv)
  have hj := (hh.add (hm.product hb hl hh)).add h₃
  have hd := (hh.add ((hn.mul (((hl.add hh).add h₃).add h₃)).add h₂)).add h₃
  obtain ⟨R,hR⟩ := ((hh.add hj).add hl).add hd
  exact ⟨R,fun h M N he => hR ⟨M,N,h,he⟩⟩

theorem kits (c r : ℕ) (hε : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ Family c r D (5/4+ε) P := by
  obtain ⟨C,D,hD,hf⟩ := MM.skinny hε
  obtain ⟨G,V,hV,hg⟩ := speed_of_square (by linarith) (MM.square hε)
  obtain ⟨P,hP⟩ := kit_height C G
  refine ⟨270+20*(D+D+V),P,by positivity,?_⟩
  intro s u N M hn hnm ht hj
  obtain ⟨a,_,w,ha,_,hw⟩ := hf N M hn hnm _ _ _ (ht.trans hnm) ht ht
  obtain ⟨b,d,v,hb,hd,hv⟩ := hf N M hn hnm _ _ _ hj ht ht
  obtain ⟨e,t,he,hv'⟩ := hg N hn _ _ ht ht
  let p : Kit s c u r := ⟨a,d,b,e⟩
  have hp : Works p N M (C*N) (G*(4*N)) (w+v+t) := by
    refine ⟨hn,hnm,ht,hj,ha.weaken (by omega) le_rfl,hd.weaken (by omega) le_rfl,
      hb.weaken (by omega) le_rfl,?_⟩
    intro K _ _ g h A hA
    obtain ⟨l,Q,hq,hl⟩ := he K g h A hA
    exact ⟨l,Q,hq.weaken (by omega) le_rfl,hl⟩
  refine ⟨p,270*(M*N)+20*(w+v+t),?_,fun K _ _ g h a y ha hy hl =>
    (rebase_ok hp ha hy hl).weaken le_rfl (hP h M N hnm)⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (Fast.growing (by linarith : (1:ℝ) ≤ 5/4+ε) hn) (Nat.cast_nonneg (α:=ℝ) M)
  have h₂ : (t:ℝ) ≤ V*M*(N:ℝ)^(5/4+ε) := by
    rw [show 9/4+ε = 1+(5/4+ε) by ring,Real.rpow_add (by positivity),Real.rpow_one,
      ← mul_assoc] at hv'
    exact hv'.trans (by gcongr)
  push_cast
  linarith only [h₁,h₂,hw,hv]

theorem ready_bound (hf : Family c r D ε P) [DecidableEq K]
    (hn : 0 < N) (hnm : N ≤ M) (ht : Fintype.card (Block s c) ≤ N)
    (hj : Fintype.card (Slot u r) ≤ M) (hz : Stage.Alphabet g b z) (ha : Good g h a) :
    Ready g (P.eval (b+h+M)) z a := by
  obtain ⟨p,w,_,hp⟩ := hf _ _ _ _ hn hnm ht hj
  have hb : Low g h (Chart s c u r) a :=
    ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1⟩
  refine ⟨ha.2.2.2.2,fun y hy hl =>
    (hp K g (b+h) a y (hb.mono (by omega)) ?_ hl).low⟩
  intro i
  rcases hy i with e|⟨j,e⟩
  · rw [e]; exact (ha.1.1 i).trans (by omega)
  · rw [← e]; exact (hz.2 j).trans (by omega)

end Rank2.Merge
