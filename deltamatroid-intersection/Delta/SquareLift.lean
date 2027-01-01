module

public import Delta.Mask

/-! A square product of represented scalars. Keeping the two index
systems separate allows the assumed square routine to operate over F. -/
@[expose] public section

namespace Delta
namespace SplitField
open Matrix Finset View
noncomputable section

variable {W F K : Type*} [Field F] [Field K] {l b : ℕ} {r : Rate}
    {v : Chart F K l} {Γ : View W F} {S : W → Finset (Fin l)}

abbrev Tiles (W F : Type*) (b l : ℕ) := Fin b → Fin b → W → Sq F l

def slot (A : Tiles W F b l) (i j : Fin l) (w : W) : Sq F b :=
  Matrix.of fun u t => A u t w i j

def tileProd (A B : Tiles W F b l) (u t : Fin b) (w : W) :=
  ∑ j : Fin b, A u j w * B j t w

theorem entry (A B : Tiles W F b l) (u t : Fin b) (i j : Fin l) (w : W) :
    (∑ k : Fin l, (slot A i k w * slot B k j w) u t) = tileProd A B u t w i j := by
  simp only [slot,Matrix.mul_apply,of_apply,tileProd,Matrix.sum_apply]
  exact sum_comm

variable {A B : Tiles W F b l}

theorem slot_paid (sq : Square F r) (hp : 0 < b) (hl : b ≤ r.limit)
    (ha : ∀ u t, Γ.Mat (A u t)) (hb : ∀ u t, Γ.Mat (B u t)) (i j : Fin l) :
    BuildMat raw Γ (l*(r.price*b*b)+b*b*l)
      (fun w => Matrix.of fun u t => tileProd A B u t w i j) := by
  let Z := fun k w => slot A i k w * slot B k j w
  have h := Plan.uniform (P := fun k Δ => Δ.Mat (Z k))
    (fun _ _ _ e v => v.mono e) (fun k =>
      sq.apply hp hl (A := slot A i k) (B := slot B k j)
        (fun u t => ha u t _ _) (fun u t => hb u t _ _))
  rw [Fintype.card_fin] at h
  refine h.bind ?_
  intro Δ _ hZ
  have hh : Fintype.card (Fin b)*Fintype.card (Fin b)*l = b*b*l := by simp
  rw [← hh]
  apply matrix
  intro u t
  have he := Build.total (r := raw) (n := 0) (f := fun k w => Z k w u t) fun k => (hZ k u t).build
  rw [Fintype.card_fin,Nat.zero_add,Nat.mul_one] at he
  exact he.congr fun w _ => entry A B u t i j w

theorem tiles (sq : Square F r) (hp : 0 < b) (hl : b ≤ r.limit)
    (ha : ∀ u t, Γ.Mat (A u t)) (hb : ∀ u t, Γ.Mat (B u t)) :
    Plan raw Γ (overhead l * (r.price*b*b)) fun Δ =>
      ∀ u t, Δ.Mat (tileProd A B u t) := by
  let M := fun (ij : Fin l × Fin l) (w : W) =>
    Matrix.of fun u t => tileProd A B u t w ij.1 ij.2
  have h := Plan.uniform (P := fun ij Δ => Δ.Mat (M ij))
    (fun _ _ _ d u => u.mono d) (fun ij => slot_paid sq hp hl ha hb ij.1 ij.2)
  rw [Fintype.card_prod,Fintype.card_fin] at h
  have cost : l*l*(l*(r.price*b*b)+b*b*l) ≤ overhead l * (r.price*b*b) := by
    have h₁ := Nat.mul_le_mul_right (r.price*b*b) (cube l)
    have h₂ := Nat.le_mul_of_pos_left (l*l*l*(b*b)) r.pos
    unfold overhead
    linarith only [h₁,h₂,Nat.zero_le (box l*(r.price*b*b))]
  exact (h.weaken cost).post fun _ _ z u t i j => z (i,j) u t

theorem square (sq : Square F r) (hp : 0 < b) (hl : b ≤ r.limit)
    {M N : W × Fin l → Sq K b}
    (ha : ∀ i j, Access v Γ S fun p => M p i j) (hb : ∀ i j, Access v Γ S fun p => N p i j) :
    Plan raw Γ (overhead l*(r.price*b*b)) fun Δ => ∀ i j,
      Access v Δ S fun p => (M p * N p) i j := by
  choose A hA e using ha
  choose B hB g using hb
  refine (tiles sq hp hl hA hB).post ?_
  intro Δ d h i j
  refine ⟨_,h i j,?_⟩
  intro w hw
  simp only [tileProd,Matrix.mul_apply]
  exact Chart.On.sum (x := fun u k => M (w,k) i u * N (w,k) u j)
    fun u => (e i u w (d.1 w hw)).mul (g u j w (d.1 w hw))

end
end SplitField
end Delta
