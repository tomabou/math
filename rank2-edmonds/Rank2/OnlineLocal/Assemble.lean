import Rank2.OnlineLocal.ToolsPlan
import Rank2.OnlineMatrix.Rate
import Rank2.UniformElim.Speed
import Rank2.UniformMM.Verified

/-! The same small matrix engine works at every border size. The
alignment routine is needed only for two points and the stage routine
only on square augmented instances. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach UniformMM
variable {c a G : ℕ} {D : ℝ} {B : Config} {u : Online.Plan} {v : OnlineMerge.Align}

noncomputable def assemble (B : Config) (u : Online.Plan) (v : OnlineMerge.Align) :
    ToolsPlan := fun d m =>
  ⟨u d (side m) (side m) m,
   Ordinal.inverse B (dim m) (Fin (side m)) (Fin (side m)),
   v d m 2,Ordinal.inverse B (dim m) (Line m) (Line m)⟩

@[macro_inline] def evaluation (B : Config) (e : Online.Executes u c a) (r : OnlineMerge.ManyEC v) :
    Executes (assemble B u v) (c+a+16384) (a+128+36) where
  resolve d m := by
    let z := c+a+16384
    let x := (e d (side m) (side m) m).mono (d:=z) (by unfold z;omega) le_rfl
    let y : EC (Ordinal.inverse B (dim m) (Fin (side m)) (Fin (side m))) z 0 :=
      Ordinal.gauss B _ (by rw [Auto.feeFin];unfold z;omega)
    let t := (r d m 2).mono (d:=z) (by unfold z;omega) le_rfl
    exact answer x y t (by omega)
  solve d m := by
    exact Ordinal.gauss B (dim m) (I:=Line m) (J:=Line m)
      (by rw [show Listing.fee (Line m)=3 from rfl];omega)
  ample := by omega

theorem certified (hD : 0 < D) (hs : UniformElim.Solves B G D 3)
    (hu : Online.Warm u (1/2)) (hv : OnlineMerge.Many v (3/4)) :
    Rated (assemble B u v) := by
  obtain ⟨l,U,P,hu,hu'⟩ := hu
  obtain ⟨j,V,Q,hv,hv'⟩ := hv
  let H := V*(Rank2.width 2:ℝ)^(1+(3:ℝ)/4)
  have hH : 0 < H := by
    have : 0 < Rank2.width 2 := by decide
    unfold H;positivity
  let E := 3*D+99
  have hE : 0 < E := by unfold E;positivity
  let C := 100+⌈E⌉₊+⌈U⌉₊+⌈H⌉₊
  refine ⟨l+j*Rank2.width 2,C,G,P,Q,?_⟩
  intro d m hd
  rw [Nat.add_mul] at hd
  have hn := size_pos m
  have hx : Rank2.width m ≤ dim m := by unfold dim;omega
  have h₀ : 0 < Rank2.width m := by unfold Rank2.width;omega
  have h₁ : j*Rank2.width 2 ≤ d :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos h₀ (n:=2))).trans (by omega)
  have h₂ : Stage.Size d (side m) (side m) m l :=
    ⟨size_side _,size_side _,by omega⟩
  obtain ⟨w,hq,hw⟩ := hu' _ _ _ _ h₂
  obtain ⟨t,hp,ht⟩ := hv' d m 2 h₁
  obtain ⟨p,ha,hr⟩ := Ordinal.inverse_speed hs hn (by norm_num) (size_fin m) (size_fin m)
  obtain ⟨s,hb,hb'⟩ := Ordinal.inverse_speed hs hn (by norm_num) (size_line m) (size_line m)
  rw [show (5:ℝ)/2+1/2 = 3 by ring] at hw
  rw [show (9:ℝ)/4+3/4 = 3 by ring] at ht
  refine ⟨Nat.mul_le_mul_right _ (show 100 ≤ C by unfold C;omega),
    raise_stage hq ((Reach.fee hu.le hw hx).trans ?_),
    raise_elim ha ((Reach.fee hE.le hr le_rfl).trans ?_),
    raise_align hp ((Reach.fee hH.le ht hx).trans ?_),
    raise_elim hb ((Reach.fee hE.le hb' le_rfl).trans ?_)⟩
  all_goals apply Nat.mul_le_mul_right;unfold C;omega

theorem ready (w : ∃ f c a, Online.Warm f (1/2) ∧ Nonempty (Online.Executes f c a))
    (r : ∃ f, OnlineMerge.Many f (3/4) ∧ Nonempty (OnlineMerge.ManyEC f)) :
    ∃ f c a, Rated f ∧ Nonempty (Executes f c a) := by
  obtain ⟨u,c,a,hu,⟨e⟩⟩ := w
  obtain ⟨v,hv,⟨y⟩⟩ := r
  have hm : UniformMM.Speed 1 1 1 3 := by
    rw [show (3:ℝ) = 9/4+3/4 by ring]
    exact UniformMM.square (by norm_num)
  obtain ⟨B,G,_,hB⟩ := hm
  obtain ⟨D,hD,hs⟩ := UniformElim.of_square (by norm_num) hB
  exact ⟨_,_,_,certified hD hs hu hv,⟨evaluation B e y⟩⟩

end Rank2.OnlineLocal.Border
