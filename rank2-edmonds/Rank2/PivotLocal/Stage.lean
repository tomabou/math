import Rank2.PivotLocal.Height

/-! Local rank-gap reduction from exponent 199/200 to 18/25 by three improvement passes. -/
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
  {δ ε : ℝ} {C Q r i j l B : ℕ} {D₀ : ℝ}

theorem achieve (sup : Supplies Q C G δ) {Z : ℕ[X]}
    (hZ : ∀ b d m h, total B C G P d m (Scale.radius Q m) b h ≤ Z.eval (b+d+m+h))
    (hn : n ≤ 4*width m) (hp : p ≤ 4*width m)
    {W : Walk d n p m}
    (hw : Rapid d n p m (B*Scale.radius Q m^398) (100*Scale.radius Q m^288)
      (length B (Scale.radius Q m)) t (price G C P d m (Scale.radius Q m)) W) :
    Stage.Achieves (search (sup.start (Scale.big Q m)) W)
      (Stage.slack (199/200) B m) (Stage.slack (18/25) (100*(Q+4)^288) m)
      (38*Scale.radius Q m^905 + t) Z := by
  intro K _ _ g b h z v₀ S x hz hv hx hS
  let r := Scale.radius Q m
  have hu : 4*width m ≤ r^401 :=
    (Scale.length Q m).trans (Nat.pow_le_pow_right (Scale.unit Q m) (by decide))
  have hi : Fintype.card (Fin n) ≤ r^401 := by rw [Fintype.card_fin]; exact hn.trans hu
  have hj : Fintype.card (Fin p) ≤ r^401 := by rw [Fintype.card_fin]; exact hp.trans hu
  have hm : Fintype.card (Line m) ≤ r^401 := by rw [line_size]; unfold width at hu; omega
  have hs : Stage.Close v₀ S x (B*r^398) :=
    hS.trans (Nat.add_le_add_left (Scale.input Q m B) _)
  obtain ⟨y,hy,hb,hc⟩ := search_ok (sup.start (Scale.big Q m)) hi hj hm hw hv hx hz hs
  have h₀ := hZ b d m 0
  rw [Nat.add_zero] at h₀
  exact ⟨y,hy.weaken le_rfl ((Nat.le_add_left ..).trans (hZ b d m h)),
    fun i => (hb i).trans (Nat.add_le_add_left ((Nat.le_add_right ..).trans h₀) _),
    hc.trans (Nat.add_le_add_left (Scale.target Q m) _)⟩

end Rank2.PivotLocal

namespace Rank2
open PivotLocal

theorem pivotLocal {ε : ℝ} (hε : 0 < ε)
    (core : ∀ δ : ℝ, 0 < δ → Local.Improve.Speed δ) : Stage.Local ε := by
  intro B
  have hδ := half_pos hε
  obtain ⟨Q,C,G,sup⟩ := supplies hδ
  obtain ⟨u,D,P,hD,hc⟩ := core _ hδ ((Q+4)^400)
  obtain ⟨Z,hZ⟩ := Heights.uniform B C G Q P
  refine ⟨100*(Q+4)^288,u,constant B C Q D ε,Z,positive B C Q hD ε,?_⟩
  intro d n p m hs
  have ho : Core d n p m Q (ε/2) D P := fun k hk hu => hc _ _ _ _ k hk hu hs
  obtain ⟨W,t,hw,ht⟩ := plan sup ho hs.1 hs.2.1 hδ hD B
  exact ⟨_,_,achieve sup hZ hs.1 hs.2.1 hw,ht.trans (time hε hD B C Q m)⟩

end Rank2
