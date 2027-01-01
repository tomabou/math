module

public import Delta.Cell

/-! A scalar need be correct only on the currently active roots. Its
matrix still diagonalizes simultaneously on all roots, including inactive
ones. Activity is tracked by the simulation and cannot be queried by a
primitive instruction. -/
@[expose] public section

namespace Delta
open Matrix Finset View
noncomputable section

variable {F K W : Type*} [Field F] [Field K] {l : ℕ} {v : Chart F K l}
    {Γ Δ : View W F} {S T : W → Finset (Fin l)} {a b : W × Fin l → K}

def Chart.On (v : Chart F K l) (U : Finset (Fin l)) (A : Sq F l) (x : Fin l → K) :=
  ∃ y, v.Enc A y ∧ ∀ i ∈ U, y i = x i

namespace Chart.On
variable {A B L : Sq F l} {x y : Fin l → K} {U : Finset (Fin l)}

theorem add (ha : v.On U A x) (hb : v.On U B y) : v.On U (A+B) (fun i => x i + y i) := by
  obtain ⟨_,e,p⟩ := ha
  obtain ⟨_,f,q⟩ := hb
  exact ⟨_,e.add f,fun i h => by rw [p i h,q i h]⟩

theorem sub (ha : v.On U A x) (hb : v.On U B y) : v.On U (A-B) (fun i => x i - y i) := by
  obtain ⟨_,e,p⟩ := ha
  obtain ⟨_,f,q⟩ := hb
  exact ⟨_,e.sub f,fun i h => by rw [p i h,q i h]⟩

theorem mul (ha : v.On U A x) (hb : v.On U B y) : v.On U (A*B) (fun i => x i * y i) := by
  obtain ⟨_,e,p⟩ := ha
  obtain ⟨_,f,q⟩ := hb
  exact ⟨_,e.mul f,fun i h => by rw [p i h,q i h]⟩

theorem sum {J : Type*} [Fintype J] {A : J → Sq F l} {x : J → Fin l → K}
    (ha : ∀ j, v.On U (A j) (x j)) : v.On U (∑ j, A j) (fun i => ∑ j, x j i) := by
  choose y e p using ha
  exact ⟨_,Chart.Enc.sum e,fun i h => sum_congr rfl fun j _ => p j i h⟩

theorem div (ha : v.On U A x) (hb : v.On U B y) (g : B^3*L*B^3 = B^3) :
    v.On U (A*(B*L*B)) (fun i => x i / y i) := by
  obtain ⟨_,e,p⟩ := ha
  obtain ⟨_,f,q⟩ := hb
  exact ⟨_,e.mul (f.reciprocal g),fun i h => by simp only [p i h,q i h,div_eq_mul_inv]⟩

end Chart.On

namespace SplitField

def Access (v : Chart F K l) (Γ : View W F) (S : W → Finset (Fin l)) (a : W × Fin l → K) :=
  ∃ A : W → Sq F l, Γ.Mat A ∧ ∀ w, Γ.live w → v.On (S w) (A w) fun i => a (w,i)

def Restrict (Γ : View W F) (S T : W → Finset (Fin l)) :=
  ∀ w, Γ.live w → T w ⊆ S w

theorem Access.congr (ha : Access v Γ S a)
    (h : ∀ w, Γ.live w → ∀ i ∈ S w, a (w,i) = b (w,i)) : Access v Γ S b := by
  obtain ⟨A,hA,u⟩ := ha
  refine ⟨A,hA,fun w hw => ?_⟩
  obtain ⟨x,e,p⟩ := u w hw
  exact ⟨x,e,fun i hi => (p i hi).trans (h w hw i hi)⟩

theorem Access.cut (ha : Access v Γ S a) (e : Γ ≤ Δ) (t : Restrict Δ S T) : Access v Δ T a := by
  obtain ⟨A,hA,u⟩ := ha
  refine ⟨A,hA.mono e,fun w hw => ?_⟩
  obtain ⟨x,h,p⟩ := u w (e.1 w hw)
  exact ⟨x,h,fun i hi => p i (t w hw hi)⟩

theorem Access.mono (ha : Access v Γ S a) (e : Γ ≤ Δ) : Access v Δ S a :=
  ha.cut e (fun _ _ => Finset.Subset.refl _)

theorem constant (v : Chart F K l) (S : W → Finset (Fin l)) {x : W → F} (h : Γ.Has x) :
    Access v Γ S fun p => v.f (x p.1) :=
  ⟨_,scalar h,fun w _ => ⟨_,v.constant (x w),fun _ _ => rfl⟩⟩

theorem zero (v : Chart F K l) (Γ : View W F) (S) : Access v Γ S 0 :=
  ⟨fun _ => 0,fun _ _ => Γ.zero,fun _ _ => ⟨_,v.zero,fun _ _ => rfl⟩⟩

theorem one (v : Chart F K l) (Γ : View W F) (S) : Access v Γ S 1 :=
  ⟨fun _ => 1,fun i j => Γ.unit i j,fun _ _ => ⟨_,v.one,fun _ _ => rfl⟩⟩

theorem arithmetic (op : Op) (ha : Access v Γ S a) (hb : Access v Γ S b) :
    Plan raw Γ (overhead l) fun Δ => Access v Δ S (fun p => op.act (a p) (b p)) := by
  obtain ⟨A,hA,u⟩ := ha
  obtain ⟨B,hB,z⟩ := hb
  unfold overhead
  cases op with
  | copy => exact Plan.pure ⟨_,hA,u⟩
  | add =>
    refine ((plus hA hB).weaken (by omega)).post ?_
    exact fun _ e h => ⟨_,h,fun w hw => (u w (e.1 w hw)).add (z w (e.1 w hw))⟩
  | sub =>
    refine ((minus hA hB).weaken (by omega)).post ?_
    exact fun _ e h => ⟨_,h,fun w hw => (u w (e.1 w hw)).sub (z w (e.1 w hw))⟩
  | mul =>
    refine ((product hA hB).weaken (by omega)).post ?_
    exact fun _ e h => ⟨_,h,fun w hw => (u w (e.1 w hw)).mul (z w (e.1 w hw))⟩
  | div =>
    refine Plan.weaken ((reciprocal hB).bind ?_) (by omega : 48*box l+2*box l ≤ 100*box l)
    rintro Δ d ⟨L,hL,he⟩
    refine (product (hA.mono d) hL).post ?_
    intro Θ e h
    exact ⟨_,h,fun w hw => (u w ((d.trans e).1 w hw)).div (z w ((d.trans e).1 w hw))
      (he w (e.1 w hw))⟩

end SplitField
end
end Delta
