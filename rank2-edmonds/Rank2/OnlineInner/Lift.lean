import Rank2.OnlineInner.Supply

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


abbrev WitnessPlan := ∀ d m, Internal.Solver d m

def Gives (f : WitnessPlan) (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, c * width m ^ 2 ≤ d →
    ∃ w, WitnessCorrect (f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

abbrev Plays (f : WitnessPlan) (c a : ℕ) := ∀ d m, EC (f d m) c a

def Final (f : WitnessPlan) (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, c * width m ^ 2 ≤ d →
    ∃ w, Internal.Correct (f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

structure Align where
  radix : ℕ
  hk : 2 ≤ radix
  thin : UniformMM.Config
  square : UniformMM.Config

noncomputable def Align.correction (S : Align) (k : ℕ) (hk : 0 < k)
    (o : Fin m) (hd : Scene.trials m ≤ d) :=
  absolute (Ordinal.product S.thin (size m) (Ax m) (Ax m) (Line k))
    (OnlineFast.avoidRows S.radix d (View.count m) 6) hk
    (Ordinal.product S.square (size m) (Ax m) (Ax m) (Ax m))
    (Ordinal.inverse S.square (size m) (Ax m) (Ax m)) o hd

noncomputable def Align.apply (S : Align) (f : WitnessPlan) : WitnessPlan :=
  fun d m => if hm : 0 < m then
    if hd : Scene.trials m ≤ d then
      combine (f d m) (S.correction (frames m) (frames_pos m) ⟨0,hm⟩ hd)
    else f d m
  else .pair (.flag false) (Scene.zero m)

theorem final_rate {ε : ℝ} (hε : 0 < ε) {f : WitnessPlan} (hf : Gives f ε) :
    ∃ S : Align, Final (S.apply f) ε := by
  obtain ⟨k,hk⟩ := OnlineFast.radix_for hε
  obtain ⟨A,P,hA,ha⟩ := OnlineFast.avoidance 6 hk
  obtain ⟨B,T,_,ht⟩ := UniformMM.thin hε
  obtain ⟨G,U,_,hg⟩ := UniformMM.square hε
  obtain ⟨D,hD,hu⟩ := UniformElim.of_square (by linarith : 2 < 9/4+ε) hg
  obtain ⟨b,E,Q,hE,hw⟩ := hf
  obtain ⟨J,hJ⟩ := total_bits P Q T U U
  obtain ⟨V,hV,hv⟩ := budget hε hA (by positivity : (0:ℝ)<3*T+99)
    (by positivity : (0:ℝ)<3*U+99) (by positivity : 0 < 3*D+99) hE
  let S : Align := ⟨k,hk.min,B,G⟩
  refine ⟨S,capacity (2*k+Fast.allowance 6) b,V,J,hV,?_⟩
  intro d m hd
  by_cases hm : 0 < m
  · obtain ⟨hd₁,hd₂,hd₃⟩ := wide hd
    rw [Align.apply,dite_eq_left hm,dite_eq_left hd₃]
    have hn := size_pos m
    have hi : Fintype.card (Ax m) ≤ size m := by rw [Read.ax_card];exact Bridge.extent _
    have hi' : Fintype.card (Ax m) ≤ MM.side (size m) 1 := by simpa [MM.side] using hi
    have hj : Fintype.card (Line (frames m)) ≤ size m := by
      rw [Book.line_card];exact frame_extent _
    have hp : Fintype.card (Line (frames m)) ≤ MM.side (size m) (1/2) := by
      rw [Book.line_card];exact frame_side _
    obtain ⟨l,hq,hl⟩ := ha d (View.count m) hd₁
    obtain ⟨w,hF,hw'⟩ := Ordinal.product_speed ht hn (by linarith) hi hi hp hj
    obtain ⟨t,hs,ht'⟩ := Ordinal.product_speed hg hn (by linarith) hi hi hi' hi
    obtain ⟨u,he,hu'⟩ := Ordinal.inverse_speed hu hn (by linarith) hi hi
    obtain ⟨r,hp,hr⟩ := hw d m hd₂
    exact ⟨_,combine_ok hp hs he (Bridge.extent m) hF hq (frame_extent m)
      (frames_pos m) ⟨0,hm⟩ hd₃ (fun c h => hJ m c h d),
      hv ⟨m,l,w,t,u,r,hl,hw',ht',hu',hr⟩⟩
  · have he : m = 0 := by omega
    rw [Align.apply,dite_eq_right hm]
    subst m
    exact ⟨_,Bridge.empty d J,by simp; positivity⟩

end Rank2.OnlineInner
