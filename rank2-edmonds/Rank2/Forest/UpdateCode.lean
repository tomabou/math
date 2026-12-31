import Rank2.Forest.StartCode

/-!
# Costed auxiliary basis update

Keeping the same labels is permitted when the divisor is nonzero.
The only transfers of control are through explicit searches. The
continuation has access to the new inverse and coordinates, specialized
to the new labels. The completed step costs O((1+t)(1+t+u)).
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A B : Wire} {x : A K} {g : Gauge K} {h t w b : ℕ}
    {M : Matrix I J K} {m : Bank A I J} {F : Data I J K} {R : Input A I J}
    {W : Matrix I Unit K} {U : Matrix Unit J K}
    {a : Bank A I Unit} {u : Bank A Unit J}
    {k : Tail A B I J} {P : B K → Prop}

def updateCode (m : Bank A I J) (R : Input A I J) (L : Labels I J)
    (a : Bank A I Unit) (u : Bank A Unit J) (k : Tail A B I J) : Code A B :=
  firstCode m R L a u (repairCode (Bank.add m (Bank.outer a u)) k 2)

def updateH (n h : ℕ) := repairH n 2 (firstH n h)
def updateW (n j : ℕ) := 40000*(n+1)*(n+j+2)

theorem firstH_ge (n h : ℕ) : 3*h+5 ≤ firstH n h :=
  (stepH_ge _ _).trans (fall_bounds n h).2.2.2
theorem update_runs (hv : Valid M F) (hf : Full F)
    (hr : Ready g R x F 4 h) (hm : Delivers g m x M 4 h)
    (ha : Delivers g a x W 4 h) (hu : Delivers g u x U 4 h) (hh : 2 ≤ h)
    (hk : ∀ G, Valid (M+W*U) G → Full G → Changes F.labels G.labels 3 →
      Bounded g (updateH (Fintype.card I) h) G →
      Runs g (k G.labels) (x,state G) P w b) :
    Runs g (updateCode m R F.labels a u k) x P
      (updateW (Fintype.card I) (Fintype.card J) + w)
      (max (updateH (Fintype.card I) h) b) := by
  let n := Fintype.card I
  let j := Fintype.card J
  unfold updateCode
  refine (first_runs hv hr hm ha hu hh
    (w := repairW n j 2 + w) (b := max (updateH n h) b) ?_).weaken ?_ ?_
  · intro G hg hb
    have he := hg.valid hv
    have hs := firstH_ge n h
    have hm' := (hm.add (ha.outer hu)).weaken (show 4+(4+(4+1)+1) ≤ 14 by decide)
      (show h+(h+h+2)+3 ≤ firstH n h by omega)
    have hr' : (M+W*U).rank ≤ count G.labels + 2 := by
      have hu' := hf.upper hv W U
      have hh' := hg.count_bound
      omega
    refine repair_runs he hb (by omega) hm' hr' ?_
    intro H ht hh
    obtain ⟨h₁,h₂⟩ := ht.valid he
    exact hk H h₁ h₂ (hg.changed.trans ht.changed) hh
  · unfold n j firstW repairW stepW updateW
    ring_nf
    omega
  · exact max_le ((repairH_ge _ _ _).trans (le_max_left ..)) le_rfl

def normalH (n h : ℕ) := invH n h + multH n (invH n h) h

omit [Online.Address I] [Online.Address J] [DecidableEq K] [Fintype I] [Fintype J] in
theorem basis_small (hm : Small g h M) (hh : 2 ≤ h) (L : Labels I J) :
    Small g h (basis M L) := by
  intro i j
  simp only [basis,Matrix.submatrix_apply,id_eq]
  cases L j with
  | inl c => exact hm _ _
  | inr r =>
    rw [Matrix.fromCols_apply_inr,Matrix.one_apply]
    split
    · exact (height_one g).trans hh
    · exact (height_zero g).trans hh

omit [Online.Address I] [Online.Address J] [DecidableEq K] in
theorem normal_height {n : ℕ} (hv : Valid M F) (hm : Small g h M) (hh : 2 ≤ h)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Bounded g (normalH n h) F := by
  have he := (basis_small hm hh F.labels).inverse hi
    (Matrix.det_ne_zero_of_left_inverse hv.transform)
  rw [hv.inverse] at he
  have hd := he.mul hm hi hi hj
  rw [hv.coordinates] at hd
  exact ⟨he.mono (Nat.le_add_right ..),hd.mono (Nat.le_add_left ..)⟩

end Rank2.Forest.Frame.Program
