import Rank2.Forest.TurnBanks

/-! Charged update of one component. When its new pivot set is
empty, no update sequence or auxiliary-column scan is run. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Turn
open Matrix Code Run Rank2.Forest.Frame Rank2.Forest.Frame.Padding
open scoped Classical

variable {I J T K : Type} [Field K] [DecidableEq K]
    [Fintype I] [Online.Address I] [Online.Address J] [Online.Address T] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq T]
    (a : Turn I J T) {A : Wire} {g : Gauge K} {x : A K} {h : ℕ}
    {Y : Matrix I J K} {Z : Matrix (I ⊕ T) J K}
    {y : Bank A I J} {z : Bank A (I ⊕ T) J}
    {F : Frame.Data a.Past J K} {r : Program.Input A a.Past J}

def update (L : Frame.Labels a.Past J) (r : Program.Input A a.Past J)
    (y : Bank A I J) (z : Bank A (I ⊕ T) J) :
    Flow A (fun _ : Frame.Labels a.Next J => Program.Live a.Next J) :=
  if Fintype.card a.Next = 0 then
    .send (names a.exchange L) (prepare a.exchange (a.oldData y) r)
  else
    .keep (.matrix (a.leftData y))
      (batch a.exchange L (Bank.pull .fst (a.oldData y)) (r.pull .fst)
        (Code.get .snd) (Bank.pull .fst (a.rightData z)))

def cost (n j t : ℕ) := 100000*n*(n+j+2)*(t+1)
def high (n j t h : ℕ) := max (h+5) (batchH n j t (h+5))

theorem normal_cost {n : ℕ} (j t : ℕ) (hn : 0 < n) :
    matCost n t 6 + batchW n j t ≤ cost n j t := by
  have ht : Program.cycleW n j ≤ 80200*n*(n+j+2) := by
    rw [Program.cycleW]
    exact Nat.mul_le_mul_right _ (by omega)
  have hu := Nat.mul_le_mul_left t ht
  unfold batchW cost prepareW matCost
  ring_nf at hu ⊢
  omega

theorem updated (hv : Frame.Valid (a.prior Y) F) (hf : Full F)
    (hr : Program.Ready g r x F 4 h)
    (hy : Delivers g y x Y 4 h) (hz : Delivers g z x Z 4 h)
    (hh : 2 ≤ h) (he : a.Modified Y Z) :
    Arrives g (a.update F.labels r y z) x
      (Achieved F.labels (a.target Z) (Fintype.card a.Steps))
      (cost (Fintype.card a.Next) (Fintype.card J) (Fintype.card a.Steps))
      (high (Fintype.card a.Next) (Fintype.card J) (Fintype.card a.Steps) h) := by
  have hm := a.old_data hy hh
  unfold update
  split
  · next hn =>
    have hm' : a.seed Y = a.target Z :=
      Matrix.ext fun i => (Fintype.card_eq_zero_iff.mp hn).elim i
    rw [←hm']
    have hc : Changes (names a.exchange F.labels) (liftTo a.exchange F).labels
        (3*Fintype.card a.Steps) := .refl _ _
    refine Arrives.send ((prepared a.exchange hm hr hh).weaken ?_ ?_)
      ⟨_,Padding.valid _ hv,Padding.full _ hf,Padding.fresh hc,rfl,rfl⟩
    · simp [prepareW,matCost,hn]
    · exact (Nat.le_add_right ..).trans (le_max_left ..)
  next hn =>
  have hl := a.left_data hy hh
  have hh' : h ≤ h+5 := Nat.le_add_right ..
  have hu := ((a.right_data hz hh).before (B := Mat a.Next a.Steps) (a.left Y)).weaken le_rfl hh'
  have hp := batched a.exchange hv hf ((hm.before (B := Mat a.Next a.Steps) (a.left Y)).weaken le_rfl hh')
    ((hr.before (B := Mat a.Next a.Steps) (a.left Y)).weaken le_rfl hh') (hh.trans hh')
    (Delivers.saved hl.small x) hu
  rw [←a.formula he]
  exact (Arrives.keep hl.pack hp).weaken (normal_cost _ _ (Nat.pos_of_ne_zero hn)) le_rfl

end Rank2.Forest.Space.Turn
