import Rank2.Internal.PulseControl

/-! Extract the two scalar identities using the origin of the rational curve.
The argument does not require the base field to contain three points. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
variable {r : Fin m → K} {v : K}

structure Id (W : Cells m K) (i j k l : Fin m) : Prop where
  fst : linear W i j k = H W i j * (P W l k + R W k l)
  snd : quad W i j k = H W i j * (P W l k * R W k l)

theorem Id.value (h : Id W i j k l) (hw : Standard W) (e : Edge W i k) (f : Edge W j k)
    (s : K) : Pulse.value W k s i j = A W k s l * B W k s l * H W i j := by
  rw [inner hw e f,h.fst,h.snd,A,B]; ring

theorem lift_open (g : K →+* L) (h : Open W k) : Open (lift g W) k := by
  unfold Open; rw [lift_edge,lift_far]; exact h

theorem lift_linear (g : K →+* L) (W : Cells m K) (i j k) :
    linear (lift g W) i j k = g (linear W i j k) := by
  simp [linear,lift,P,H,R]

theorem lift_quad (g : K →+* L) (W : Cells m K) (i j k) :
    quad (lift g W) i j k = g (quad W i j k) := by
  simp [quad,lift,H,Rank2.Prime.path,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem coefficients {s : Ext K} {a b : K} (hn : s ≠ 0) (hs : Rank2.Prime.At s 0)
    (he : s * inc K a + s^2 * inc K b = 0) : a = 0 ∧ b = 0 := by
  have hh : inc K a + s * inc K b = 0 := by
    apply mul_left_cancel₀ hn
    rw [mul_add,←mul_assoc,←pow_two,he,mul_zero]
  have ht := (Rank2.Prime.At.const a).add (hs.mul (Rank2.Prime.At.const b))
  rw [hh,zero_mul,add_zero] at ht
  have ha := ht.unique (Rank2.Prime.At.zero K)
  rw [ha,map_zero,zero_add] at hh
  exact ⟨ha,(map_eq_zero (inc K)).mp ((mul_eq_zero.mp hh).resolve_left hn)⟩

theorem get_id (hw : Silent W (Support.all m)) (hf : Full W)
    (hp : Naji.Prime (Edge W)) (h : Open W k) (e : Edge W i k) (f : Edge W j k)
    (g : Edge W i j) (hn : Far W k l) : Id W i j k l := by
  obtain ⟨Z,hs⟩ := sample hw k
  obtain ⟨r,v,hr⟩ := sample_rates hw hf hp hs
  let Y := lift (inc K) W
  have hy := (lift_silent (inc K) hw)
  have e' : Edge Y i k := (to_lift _ _).edge e
  have f' : Edge Y j k := (to_lift _ _).edge f
  have g' : Edge Y i j := (to_lift _ _).edge g
  have hn' : Far Y k l := by unfold Y; rw [lift_far]; exact hn
  have hh := common hy hs.silent.standard ((lift_full _ _).mpr hf) hs.forward hr
    (lift_open (inc K) h) e' f' g' hn'
  rw [inner hy.standard e' f',lift_linear,lift_quad,lift_H,A,B] at hh
  have h₁ := (formal_ne W k)
  have hu := coefficients (a := linear W i j k - H W i j * (P W l k+R W k l))
      (b := quad W i j k - H W i j * (P W l k*R W k l)) h₁.1 h₁.2 (by
    simp only [map_mul,map_sub,map_add]
    change _ + _ = 0
    rw [show R (lift (inc K) W) k l = inc K (R W k l) from rfl,
      show P (lift (inc K) W) l k = inc K (P W l k) from rfl] at hh
    linear_combination hh)
  exact ⟨sub_eq_zero.mp hu.1,sub_eq_zero.mp hu.2⟩

theorem scaled (hw : Silent W (Support.all m)) (hf : Full W)
    (hp : Naji.Prime (Edge W)) {p q} (e : Edge W i k) (f : Edge W j k) (g : Edge W i j)
    (e' : Edge W p k) (f' : Edge W q k) (g' : Edge W p q) (s : K) :
    value W k s i j * H W p q = value W k s p q * H W i j := by
  obtain ⟨Z,hs⟩ := sample hw k
  obtain ⟨r,v,hr⟩ := sample_rates hw hf hp hs
  have hy := lift_standard (inc K) hw.standard
  have ht := to_lift (inc K) W
  have hh := proportional hy hs.forward hr (ht.edge e) (ht.edge f) (ht.edge g)
    (ht.edge e') (ht.edge f') (ht.edge g')
  rw [inner hy (ht.edge e) (ht.edge f),inner hy (ht.edge e') (ht.edge f')] at hh
  simp only [lift_linear,lift_quad,lift_H] at hh
  have h₁ := formal_ne W k
  have hu := coefficients (a := linear W i j k * H W p q - linear W p q k * H W i j)
      (b := quad W i j k * H W p q - quad W p q k * H W i j) h₁.1 h₁.2 (by
    simp only [map_mul,map_sub]
    linear_combination hh)
  rw [inner hw.standard e f,inner hw.standard e' f']
  linear_combination s*hu.1 + s^2*hu.2

end Rank2.Internal.Pulse
