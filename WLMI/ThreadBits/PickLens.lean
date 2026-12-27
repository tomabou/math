import WLMI.ThreadBits.PickFold

/-! # Realization of the lens and both rectangular products used in a return -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

def queryFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (r b : ℕ) :=
  max b (Inverse.price C F (r+r) b)
structure Returning (C : Machine K) (F : MM.Family a a a (a+a+d)) (T : Kit K n r t) : Prop
    extends Ready C F T where
  selects : Selects T.lens
  back : ∀ {b} (A : Sq K r) (Y : Mat K r n), Table C.g Y b →
    Product.Charged C (Product.fee C F.rule (r+r) b) T.back A Y
  query : ∀ {b} (Y : Mat K r n) (w : Wt n), Table C.g Y b →
    C.safe (queryFee C F r b) (tree T.lens.code.program)
      ((Picker.matrixWeight C n r).repr (Y,w))

theorem guideTable {Y : Mat K r n} (h : Table C.g Y b) : Table C.g (Skin.guide Y) b := by
  have he : Skin.guide Y = (Height.side Y (1 : Sq K r)).submatrix id (Flag.slot n r).symm := by
    ext i j
    obtain ⟨j,rfl⟩ := (Flag.slot n r).surjective j
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact Wood.side_lo Y (1 : Sq K r) i j
    | inr j => exact Wood.side_hi Y (1 : Sq K r) i j
  rw [he]
  exact h.identity.select _


set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem returning (C : Machine K) (L : Laws C) (F : MM.Family a a a (a+a+d)) (ha : 0 < a)
    (hr : 0 < r) (n : ℕ) :
    Returning C F (Skin.kit (Gauss.scheme F ha _) (Fast.stretch_pos F _) hr n) := by
  let R := Gauss.scheme (K:=K) F ha (2*(r+r))
  have h₁ : r ≤ r+r := by omega
  have h₂ : 0 < r+r := by omega
  have h₃ : r+r ≤ n+(r+r) := by omega
  refine ⟨concrete C L F ha hr n,kit_selects R (Fast.stretch_pos F _) hr n,?_,?_⟩
  · intro b A Y h
    exact Product.pad C h₁ (Nat.le_add_right n (r+r)) h₁
      (Fast.wide R h₂ h₃) A Y (Product.fast C F ha h₂ h₃ (.inr (h.resize _ _)))
  intro b Y w h
  apply Runs.use ((Picker.matrixWeight C (n+r) r).repr (K:=ℚ) (Skin.guide Y,Skin.zeros w r))
  · exact ⟨C.free rfl,C.repr (p:=Skin.guideCode)
      (Twin.Proofs.WLMI.Skin.guideCode C.link) (Y,w)⟩
  · apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    let i : Fin (n+r) := ⟨0,by omega⟩
    let E := Gauss.fast (K:=K) F ha h₂ h₁ le_rfl
    have hp : r+r ≤ 2^(LV.logR r) := by
      rw [← two_mul]; exact Nat.le_pow_clog (by decide) _
    let O := Reduce.Sort.order (K:=K) i (LV.logR r) h₂ hp
    have f : Picker.Format C E O (queryFee C F r b) b := by
      refine ⟨?_,le_max_left ..,Twin.Proofs.WLMI.Gauss.fast C.link F ha h₂ h₁ le_rfl,
        Twin.Proofs.WLMI.Reduce.Sort.order C.link i (LV.logR r) h₂ hp,
        Picker.sorting i _ h₂ hp⟩
      intro A hx
      exact (Inverse.run_fast C F ha h₂ h₁ le_rfl (X:=A) hx).mono (le_max_right ..)
    exact Picker.select_safe L i f _ _ (guideTable h) ((n+r)/r+1)

theorem nearReturning (C : Machine K) (L : Laws C) (F : Flag.Tiers.Sharp)
    (hr : 0 < r) (n : ℕ) :
    Returning C (a:=1000) (d:=251) F (Skin.Local.nearKit F hr n) :=
  returning C L (a:=1000) (d:=251) F (by decide) hr n

end WLMI.ThreadBits.Wide
