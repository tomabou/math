import WLMI.ThreadBits.PanelFlush

/-! # Heights of the wide-band query values, including truncated slices -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.ThreadBits.TileChecks
open WLMI.History WLMI.Height WLMI.Model WLMI.Chase WLMI.Ordering
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K]
    {n d k b l j m r w h u χ : ℕ} {x : V} {B : Panel.Pack K n d k}


theorem pieceOrZero (A : Tab K k d) (R : Perm k) (lo : ℕ) (j : Fin d) :
    Bands.piece A R lo j = 0 ∨ ∃ t, Bands.piece A R lo j = A t j := by
  unfold Bands.piece
  cases MM.inside k lo with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨R.1 i,rfl⟩

theorem left (B : Panel.Pack K n d k) (i : Fin n) (j : Fin (d+k)) :
    Gate (Values B) (Values B) 0 (Panel.left B i j) := by
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
  · simp only [Panel.left,finSumFinEquiv_apply_left,Half.joinL]
    exact Gate.read (.inl (.inl (.x i j)))
  · simp only [Panel.left,finSumFinEquiv_apply_right,Half.joinR,Panel.mark]
    exact Gate.indicator _

theorem raw (B : Panel.Pack K n d k) (i : Fin n) (j : Fin (d+k)) :
    Gate (Values B) (Values B) 0 (Bands.raw B i j) := by
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
  · simp only [Bands.raw,finSumFinEquiv_apply_left,Half.joinL]
    exact Gate.read (.inl (.inl (.x i j)))
  · simp only [Bands.raw,finSumFinEquiv_apply_right,Half.joinR,Pi.zero_apply]
    exact Gate.zero

theorem dot (B : Panel.Pack K n d k) (R : Perm k) (lo w : ℕ) (i : Fin n) (t : Fin w) :
    Gate (Values B) (Values B) (1+(d+k))
      (Panel.dots (Bands.slice B.2.P R lo w) (Panel.left B i) t) := by
  simp only [Panel.dots,dotProduct,Bands.slice]
  have hx := Gate.sum (Finset.univ : Finset (Fin (d+k)))
    (S:=Values B) (C:=Values B) (t:=1)
    (f:=fun j => Panel.left B i j * Bands.piece B.2.P R (lo+t.val) j)
  rw [Finset.card_univ,Fintype.card_fin] at hx
  apply hx
  intro j _
  rcases pieceOrZero B.2.P R (lo+t.val) j with hz | ⟨v,he⟩
  · rw [hz,mul_zero]
    exact Gate.zero.pad
  · rw [he,mul_comm]
    exact (left B i j).mul (.inl (.inr (.p v j)))

theorem delta (B : Panel.Pack K n d k) (R : Perm k) (lo w : ℕ) (i : Fin n) (j : Fin (d+k)) :
    Gate (Values B) (Values B) (1+(d+k)+1+w) (Bands.delta B R lo w i j) := by
  let x := Panel.dots (Bands.slice B.2.P R lo w) (Panel.left B i)
  have hx := Gate.sum (Finset.univ : Finset (Fin w)) (S:=Values B) (C:=Values B)
    (t:=1+(d+k)+1) (f:=fun t => x t * Bands.piece B.2.Q R (lo+t.val) j)
  rw [Finset.card_univ,Fintype.card_fin] at hx
  apply hx
  intro t _
  rcases pieceOrZero B.2.Q R (lo+t.val) j with hz | ⟨v,he⟩
  · rw [hz,mul_zero]
    exact Gate.zero.mono (Nat.zero_le _)
  · rw [he,mul_comm]
    exact (dot B R lo w i t).mul (.inl (.inr (.q v j)))

end WLMI.ThreadBits.TileChecks

namespace WLMI.ThreadBits.Panels
open WLMI.PivotBits WLMI.PivotBits.Wide
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n d k w b : ℕ}

def queryFee (C : Machine K) (d k b : ℕ) :=
  b + (1+(d+k)+1+2*k+1)*(b+C.g.loss+1)

theorem queryJoint (hn : 0 < n) (P : Bands.Page K n d k) (lo : ℕ)
    (hw : w ≤ 2*k) (hv : Joint C.g (Values P.box) b) (z : Chase.Node n) :
    Joint C.g (fun x => ∃ j, Bands.query hn P lo w z j = x) (queryFee C d k b) := by
  apply hv.advance hv
  rintro _ ⟨j,rfl⟩
  exact ((TileChecks.raw P.box (Bands.takeRow hn P z) j).mono (Nat.zero_le _)).add
    ((TileChecks.delta P.box P.sorting lo w (Bands.takeRow hn P z) j).mono (by omega))

theorem queryHeight (hn : 0 < n) (P : Bands.Page K n d k) (lo : ℕ)
    (hw : w ≤ 2*k) (hv : Joint C.g (Values P.box) b) (z : Chase.Node n) (j : Fin (d+k)) :
    C.small (queryFee C d k b) (C.code (Bands.query hn P lo w z j)) :=
  C.bound (queryJoint hn P lo hw hv z) ⟨j,rfl⟩

end WLMI.ThreadBits.Panels
