import Rank2.PivotLocal.Increase

/-! Fix the square and rectangular kernel families uniformly. The ambient rectangle is padded to the square of the active panel size. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}
  {δ ε : ℝ} {C Q r i j : ℕ}

def thinCost (C s : ℕ) (δ : ℝ) :=
  13*((s*s)*(s*s)) + ⌈(C:ℝ) * ((s*s:ℕ):ℝ)^(2+δ)⌉₊

def ThinBank (C : ℕ) (δ : ℝ) :=
  ∀ s : ℕ, 0 < s →
    ∀ (I J E : Type) [Fintype I] [Fintype J] [Fintype E],
      Fintype.card I ≤ s*s → Fintype.card J ≤ s*s → Fintype.card E ≤ s →
      ∃ q : MM.Product I J E, MM.Valid q (thinCost C s δ) (C*(s*s))

theorem thin_half (s : ℕ) : s ≤ MM.side (s*s) (1/2) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [← sq,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem thin (hδ : 0 < δ) : ∃ C : ℕ, ThinBank C δ := by
  obtain ⟨C,_,hC⟩ := MM.thin hδ
  refine ⟨C,?_⟩
  intro s hs I J E _ _ _ hi hj he
  have hu : MM.side (s*s) 1 = s*s := by simp only [MM.side,Real.rpow_one,Nat.ceil_natCast]
  obtain ⟨q,w,hq,hw⟩ := hC (s*s) (Nat.mul_pos hs hs) I J E (hu.symm ▸ hi)
    (hu.symm ▸ hj) (he.trans (thin_half _))
  have hh := Nat.cast_le (α := ℝ) |>.mp (hw.trans (Nat.le_ceil _))
  exact ⟨q,hq.weaken (hh.trans (Nat.le_add_left ..)) le_rfl⟩

structure Supplies (Q C G : ℕ) (δ : ℝ) : Prop where
  large : 2000 ≤ Q
  thin : ThinBank C δ
  square : ∀ r ≥ Q, Large.Square r
  solve : ∀ r ≥ Q, Eliminate r G

theorem supplies (hδ : 0 < δ) : ∃ Q C G, Supplies Q C G δ := by
  obtain ⟨C,hC⟩ := thin hδ
  obtain ⟨q,hq⟩ := square_family
  obtain ⟨p,G,hp⟩ := elimination_family
  exact ⟨2000+q+p,C,G,by omega,hC,fun r hr => hq r (by omega),
    fun r hr => hp r (by omega)⟩

namespace Supplies

theorem make (a : Supplies Q C G δ) (hp : 0 < s)
    (p : Scheme n (s^3) H' t) (hn : s+s ≤ n) (hu : n ≤ s*s) :
    Nonempty (Rig s n (thinCost C s δ) (C*(s*s)) t H') := by
  classical
  let mm : ∀ {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
      [Online.Address I] [Online.Address J] [Online.Address E], MM.Product I J E :=
    fun {I J E} _ _ _ _ _ _ =>
      if h : Fintype.card I ≤ s*s ∧ Fintype.card J ≤ s*s ∧ Fintype.card E ≤ s then
        (a.thin s hp I J E h.1 h.2.1 h.2.2).choose
      else Code.matrix fun _ _ => .lit false
  have hs : s ≤ n := le_trans (Nat.le_add_right ..) hn
  have hw : s^3 ≤ thinCost C s δ := by
    have h : s^3 ≤ s^4 := Nat.pow_le_pow_right hp (by decide)
    exact h.trans ((show s^4 ≤ 13*((s*s)*(s*s)) by
      rw [show s^4 = (s*s)*(s*s) by ring]
      exact Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_right ..))
  refine ⟨hp,hn,⟨hs.trans hu,Nat.mul_pos hp hp,Nat.le_add_right ..,@mm,@p.solve,?_,?_⟩,p⟩
  · intro I J E _ _ _ _ _ _ hi hj he
    simp only [mm,dite_eq_left (show Fintype.card I ≤ s*s ∧ Fintype.card J ≤ s*s ∧
      Fintype.card E ≤ s from ⟨hi,hj,he⟩)]
    exact (a.thin s hp I J E hi hj he).choose_spec
  · intro I J _ _ _ _ hi hj
    exact Increase.gauss (p.elim (hi.trans hs) (hj.trans hs)) hw (Nat.mul_le_mul_left _ hu)

theorem rig (a : Supplies Q C G δ) (hr : Q ≤ r) (hj : 200 ≤ j) (hj' : j ≤ 225) :
    Nonempty (Rig (r^j) (r^(j+1)) (thinCost C (r^j) δ) (C*(r^j*r^j))
      (G*(4*r^(j+1))) (r^(j+2))) := by
  have hr' := a.large.trans hr
  have hu : 1 ≤ r := by omega
  have p : Scheme (r^(j+1)) ((r^j)^3) (r^(j+2)) (G*(4*r^(j+1))) := by
    rw [← pow_mul]
    let e := Scheme.ofPowers (a.square _ hr) (a.solve _ hr) (by omega)
      (k := j+1) (z := j*3-2) (by omega) (by omega)
    rw [show j*3-2+2 = j*3 by omega] at e
    exact e
  refine a.make (pow_pos hu _) p ?_ ?_
  · rw [pow_succ,← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hu (by omega)

def start (a : Supplies Q C G δ) (hr : Q ≤ r) :
    Scheme (r^401) (r^905) (r^402) (G*(4*r^401)) :=
  Scheme.ofPowers (a.square _ hr) (a.solve _ hr) ((by decide : 13 ≤ 2000).trans (a.large.trans hr))
    (k := 401) (z := 903) (by decide) (by decide)

end Supplies
end Rank2.PivotLocal
