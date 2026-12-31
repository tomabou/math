import Rank2.Forest.BuilderFlow
import Rank2.Meso.Delayed
import Rank2.Integral

/-! The dynamic charge for extending a pivot basis. The size of the
incoming group controls both the replication count and the thin solve. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Feeder
open Code Run Polynomial Elim Stripe Meso.Delay
open scoped Classical

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {m n p b d w H G t h : ℕ} {ε D : ℝ} {P : ℕ[X]}

def solveW (D ε : ℝ) (m t : ℕ) :=
  ⌈D*(20*width m:ℝ)*(width t:ℝ)^(5/4+ε)⌉₊
def raw (D ε : ℝ) (m d w t : ℕ) :=
  77*steps d t*w + solveW D ε m t
def work (D ε : ℝ) (m d w t : ℕ) := 123*raw D ε m d w t

def height (m H G t h : ℕ) :=
  Builder.extendH (8*width m) (H+t+1) (8*width t) (G*(8*width t)) h

theorem height_poly (G : ℕ) :
    ∃ P : ℕ[X], ∀ m H t h : ℕ, t ≤ 8*width m →
      h + height m H G t h ≤ P.eval (m+H+h) := by
  let A := {i : ℕ × ℕ × ℕ × ℕ // i.2.2.1 ≤ 8*width i.1}
  let L := fun i : A => i.val.1+i.val.2.1+i.val.2.2.2
  have hm : Poly L (fun i : A => i.val.1) := Poly.basic (fun i => by unfold L; omega)
  have hH : Poly L (fun i : A => i.val.2.1) := Poly.basic (fun i => by unfold L; omega)
  have hh : Poly L (fun i : A => i.val.2.2.2) := Poly.basic (fun _ => Nat.le_add_left ..)
  have hn := (Poly.const _ 8).mul ((Poly.const _ 1).add hm)
  have ht : Poly L (fun i : A => i.val.2.2.1) := hn.mono (fun i => i.property)
  have hs := (Poly.const _ 8).mul ((Poly.const _ 1).add ht)
  have hc := (hH.add ht).add (Poly.const _ 1)
  have hd := (Poly.const _ G).mul hs
  have ha := (hh.add (hn.product hc hh hh)).add (Poly.const _ 3)
  have hu := hn.product hc (hn.inverse ha) ha
  have hb := (ha.add (hn.product hc ha hu)).add (Poly.const _ 3)
  obtain ⟨P,hP⟩ := hh.add ((ha.add (hs.gauss ha hd)).add hb)
  exact ⟨P,fun m H t h he => hP ⟨(m,H,t,h),he⟩⟩

theorem work_lower (_hr : Room m n p b d w H) :
    w ≤ raw D ε m d w t := by
  apply Nat.le_trans _ (Nat.le_add_right ..)
  exact Nat.le_mul_of_pos_left _ (by unfold steps; positivity)

theorem full (hr : Room m n p b d w H) :
    Full (8*width m) (8*b) t (raw D ε m d w t) (H+t+1) := by
  have hd := hr.pos
  have hs : steps (8*d) t ≤ steps d t :=
    Nat.add_le_add_right (Nat.div_le_div_left (by omega) hd) _
  exact (hr.mul.dynamic (by omega) t).weaken
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)).trans (Nat.le_add_right ..)) le_rfl

def Equipped (G : ℕ) (D ε : ℝ) :=
  ∀ m n p b d w H : ℕ, Room m n p b d w H →
    ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T], Fintype.card I ≤ 8*b →
      Fintype.card J ≤ 8*width m → Fintype.card T ≤ 8*b →
      ∃ p : Builder I J T, Ready p (8*width m) (raw D ε m d w (Fintype.card T))
        (H+Fintype.card T+1) (8*width (Fintype.card T)) (G*(8*width (Fintype.card T)))

theorem equip (he : 0 < ε) :
    ∃ (G : ℕ) (D : ℝ), 0 < D ∧ Equipped G D ε := by
  have hh := Thin.speed (s := 9/4+ε) (by linarith)
    (Elim.speed_of_square (by linarith) (MM.square he))
  rw [show 9/4+ε-1 = 5/4+ε by ring] at hh
  obtain ⟨G,D,hd,hg⟩ := hh
  refine ⟨G,D,hd,?_⟩
  intro m n p b d w H hr I J T _ _ _ hi hj ht
  have hs := hr.narrow
  have hn : Fintype.card J + width (Fintype.card T) ≤ 20*width m := by
    unfold width at *
    omega
  have hu : (Fintype.card J:ℝ) + width (Fintype.card T) ≤ 20*width m := by exact_mod_cast hn
  obtain ⟨a,t,ha,hw⟩ := hg (width (Fintype.card T)) (by unfold width; omega) T J
    (by unfold width; omega)
  have hm : t ≤ solveW D ε m (Fintype.card T) := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact hw.trans (le_trans (by gcongr) (Nat.le_ceil _))
  refine ready_of_full (full hr) (hr.mul.large.trans (work_lower hr)) (by omega) ht
    (hr.mul.outer.trans (work_lower hr)) hi hj le_rfl (z := a) ?_
  intro K _ _ g h M hM
  obtain ⟨r,Q,hQ,hv⟩ := ha K g h M hM
  exact ⟨r,Q,hQ.weaken (hm.trans (Nat.le_add_left ..)) le_rfl,hv⟩

end Rank2.Forest.Space.Feeder
