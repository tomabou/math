import Rank2.Union.Fibers

/-! A path-ratio bound. The size charged for a product of two old
ratios is additive because it joins disjoint old components. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
namespace Flat
variable {H H' : Flat m K} {t : Ends m} {d : Change m} {a b i j : Line m}
    {g : Gauge K} {h : ℕ}

def Width (g : Gauge K) (h : ℕ) (H : Flat m K) :=
  ∀ a ∈ H.live, ∀ b ∈ H.live, H.root a = H.root b →
    height g (H.wt a / H.wt b) + (h+5) ≤ (H.toRoute.fiber (H.root a)).card * (h+5) + 2

theorem Picked.cross (hH : H.Valid) (hp : H.Picked t c d)
    (ha : a ∈ (H.applyChange t c d).live) (_hb : b ∈ (H.applyChange t c d).live)
    (he : (H.applyChange t c d).root a = (H.applyChange t c d).root b)
    (hi : H.root a = d.i) (hj : H.root b ≠ d.i) :
    t.l ∈ H.live ∧ t.r ∈ H.live ∧ H.root a = H.root t.l ∧ H.root b = H.root t.r ∧
      (H.applyChange t c d).wt a / (H.applyChange t c d).wt b =
      (H.wt a / H.wt t.l) * c * (H.wt t.r / H.wt b) := by
  obtain ⟨ho,hr⟩ := hp.changed hH ha hi
  obtain ⟨hl,hk,_,hl',hk'⟩ := hp.join ho
  have he' := (unchanged H d.i d.j d.off (H.factor t c d) hj).1
  refine ⟨hl,hk,hi.trans hl',he'.symm.trans (he.symm.trans (hr.trans hk')),?_⟩
  simp only [applyChange,move,hi,hj,ite_false,ite_true,factor,ho,Bool.false_eq_true,div_eq_mul_inv]
  ring

theorem Width.cross (hH : H.Valid) (hw : H.Width g h) (hp : H.Picked t c d)
    (hc : height g c ≤ h)
    (ha : a ∈ (H.applyChange t c d).live) (hb : b ∈ (H.applyChange t c d).live)
    (he : (H.applyChange t c d).root a = (H.applyChange t c d).root b)
    (hi : H.root a = d.i) (hj : H.root b ≠ d.i) :
    ∃ z u, Fits g z u ((H.applyChange t c d).wt a / (H.applyChange t c d).wt b) ∧
      u + (h+5) ≤ ((H.applyChange t c d).toRoute.fiber ((H.applyChange t c d).root a)).card *
        (h+5) := by
  obtain ⟨hl,hr,hl',hr',hf⟩ := hp.cross hH ha hb he hi hj
  have hd := hp.size hH ha hb he (by rw [hi]; exact Ne.symm hj)
  have hu := Nat.mul_le_mul_right (h+5) hd
  rw [Nat.add_mul] at hu
  have hx := hw a (hp.subset hH ha) t.l hl hl'
  have hy := hw t.r hr b (hp.subset hH hb) hr'.symm
  rw [← hr'] at hy
  obtain ⟨z,hz⟩ := Fits.of_height (g:=g) (le_refl (height g (H.wt a / H.wt t.l)))
  obtain ⟨w,hw⟩ := Fits.of_height (g:=g) (le_refl (height g (H.wt t.r / H.wt b)))
  obtain ⟨k,hk⟩ := Fits.of_height hc
  rw [hf]
  exact ⟨_,_,(hz.mul hk).mul hw,by omega⟩

theorem Width.next (hH : H.Valid) (hw : H.Width g h) (hp : H.Picked t c d)
    (hc : height g c ≤ h) : (H.applyChange t c d).Width g h := by
  intro a ha b hb he
  by_cases hx : H.root a = H.root b
  · rw [hp.weight hH ha hx]
    exact (hw a (hp.subset hH ha) b (hp.subset hH hb) hx).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_card (hp.fiber hH ha))) 2)
  by_cases hi : H.root a = d.i
  · obtain ⟨z,u,hz,hu⟩ := hw.cross hH hp hc ha hb he hi (by rw [← hi]; exact Ne.symm hx)
    have := hz.height_le
    omega
  have hj : H.root b = d.i := by
    by_contra hh
    simp [applyChange,move,Route.move,hi,hh] at he
    exact hx he
  obtain ⟨z,u,hz,hu⟩ := hw.cross hH hp hc hb ha he.symm hj hi
  obtain ⟨w,hv⟩ := hz.inv
  rw [inv_div] at hv
  rw [he]
  have := hv.height_le
  omega
end Flat
end Rank2.Local
