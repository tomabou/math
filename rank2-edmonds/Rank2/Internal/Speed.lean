import Rank2.Internal.Work
import Rank2.Integral
import Rank2.Fast.AvoidBound

/-! The complete costed bridge from a scalar witness to the
internal certificate. Neither its alphabet coefficient nor the
height polynomial depends on the unpadded input size. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Growth Polynomial

variable {ε : ℝ} {a b d m : ℕ} {A B C D E : ℝ}

structure Charges (ε A B C D E : ℝ) where
  m : ℕ
  l : ℕ
  w : ℕ
  t : ℕ
  u : ℕ
  b : ℕ
  avoid : (l:ℝ) ≤ A * (width (View.count m):ℝ)^(1+ε)
  thin : (w:ℝ) ≤ B * (size m:ℝ)^(2+ε)
  square : (t:ℝ) ≤ C * (size m:ℝ)^(9/4+ε)
  elim : (u:ℝ) ≤ D * (size m:ℝ)^(9/4+ε)
  witness : (b:ℝ) ≤ E * (width m:ℝ)^(5/2+ε)

theorem budget (hε : 0 < ε) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hE : 0 < E) :
    ∃ V : ℝ, 0 < V ∧ ∀ p : Charges ε A B C D E,
      (combineW p.m p.b (absoluteW p.m (frames p.m) p.l p.w p.t p.u):ℝ)
        ≤ V * (width p.m:ℝ)^(5/2+ε) := by
  let m := fun p : Charges ε A B C D E => p.m
  have hl := Growth.scale hA (by linarith : 0 ≤ 1+ε) (count_growth m) (g := fun p => p.l)
    (fun p => p.avoid)
  have hw := Growth.scale hB (by linarith : 0 ≤ 2+ε) (size_growth m) (g := fun p => p.w)
    (fun p => p.thin)
  have ht := Growth.scale hC (by linarith : 0 ≤ 9/4+ε) (size_growth m) (g := fun p => p.t)
    (fun p => p.square)
  have hu := Growth.scale hD (by linarith : 0 ≤ 9/4+ε) (size_growth m) (g := fun p => p.u)
    (fun p => p.elim)
  have hb : Growth m (5/2+ε) (fun p => p.b) := ⟨E,hE,fun p => p.witness⟩
  exact total_growth hε hl hw ht hu hb

def capacity (a b : ℕ) := 7*a+b+113

theorem wide (hd : capacity a b * width m ^ 2 ≤ d) :
    a * width (View.count m) ≤ d ∧ b * width m ^ 2 ≤ d ∧ Scene.trials m ≤ d := by
  have he : width (View.count m) ≤ 7 * width m := by unfold width View.count; omega
  have hi : width m ≤ width m ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by unfold width; omega)
  have hx : a * width (View.count m) ≤ 7*a * width m ^ 2 := by
    rw [Nat.mul_comm 7 a,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ hi))
  have hy : Scene.trials m ≤ 113 * width m ^ 2 :=
    le_trans (by unfold Scene.trials width; omega : Scene.trials m ≤ 113 * width m)
      (Nat.mul_le_mul_left _ hi)
  unfold capacity at hd
  rw [Nat.add_mul,Nat.add_mul] at hd
  omega

theorem empty (d : ℕ) (P : ℕ[X]) :
    Correct (Code.pair (.flag false) (Scene.zero 0) : Solver d 0) 0 P := by
  intro K _ _ g c h z T
  exact Fin.elim0 T.root

theorem speed (hε : 0 < ε) (hwit : WitnessSpeed ε) : Internal.Speed ε := by
  obtain ⟨a,A,P,hA,ha⟩ := Fast.avoidance 6 hε
  obtain ⟨B,hB,hb⟩ := MM.thin hε
  obtain ⟨C,hC,hc⟩ := MM.square hε
  obtain ⟨G,D,hD,hg⟩ := Elim.speed_of_square (by linarith : 2 < 9/4+ε) (MM.square hε)
  obtain ⟨b,E,Q,hE,hw⟩ := hwit
  obtain ⟨J,hJ⟩ := total_bits P Q B C G
  obtain ⟨V,hV,hv⟩ := budget hε hA (Nat.cast_pos.mpr hB) (Nat.cast_pos.mpr hC) hD hE
  refine ⟨capacity a b,V,J,hV,?_⟩
  intro d m hd
  by_cases hm : 0 < m
  · obtain ⟨hd₁,hd₂,hd₃⟩ := wide hd
    have hn := size_pos m
    have hi : Fintype.card (Ax m) ≤ size m := by rw [Read.ax_card]; exact extent _
    have hi' : Fintype.card (Ax m) ≤ MM.side (size m) 1 := by simpa [MM.side] using hi
    have hk : Fintype.card (Line (frames m)) ≤ MM.side (size m) (1/2) := by
      rw [Book.line_card]; exact frame_side _
    obtain ⟨q,l,hq,hl⟩ := ha d (View.count m) hd₁
    obtain ⟨F,w,hF,hw'⟩ := hb _ hn _ _ _ hi' hi' hk
    obtain ⟨f,t,hf,ht⟩ := hc _ hn _ _ _ hi' hi' hi'
    obtain ⟨e,u,he,hu⟩ := hg _ hn _ _ hi hi
    obtain ⟨p,r,hp,hr⟩ := hw d m hd₂
    exact ⟨_,_,combine_ok hp hf he (extent m) hF hq (frame_extent m)
      (frames_pos m) ⟨0,hm⟩ hd₃ (fun c h => hJ m c h d),
      hv ⟨m,l,w,t,u,r,hl,hw',ht,hu,hr⟩⟩
  · have he : m = 0 := by omega
    subst m
    exact ⟨_,_,empty d J,by simp; positivity⟩

end Rank2.Internal.Bridge
