import Rank2.UniformMM.Pad

/-! Direct dot products below a fixed cutoff. This avoids padding
tiny numerical examples to a higher power of the tensor dimensions.
For every q we count a pair of matrix reads, a product and a sum per
term, including the cost of constructing all indices in the tape. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open Emission
variable {h w q : ℕ}

def direct (h w q : ℕ) : Product h w q :=
  matrix fun i j => sum fun l => op .mul (fst.get i l) (snd.get l j)

def directW (h w q : ℕ) := Code.matCost h w (10*q+1)

theorem direct_valid (h w q : ℕ) : MM.Valid (direct h w q).code (directW h w q) q := by
  intro K _ _ g d e b c A B ha hb
  let W := Input h w q
  have hA : Reads g (fst.code : Code W.w _) (A,B) A 0 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hB : Reads g (snd.code : Code W.w _) (A,B) B 0 (c+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hd := mul_ne_zero ha.pos hb.pos
  have he := ha.bound.mul hb.bound
  have hz := Computes.zero (A:=W.w) g (A,B) hd he
  unfold direct directW
  rw [code_matrix,gridCost]
  apply Code.matrix_computes hd (he.mono (Nat.le_add_right ..))
  intro i j
  rw [Matrix.mul_apply]
  apply sum_computes (w:=9) hz
  intro l
  rw [code_op,code_get,code_get]
  exact (Code.get_computes i l hA ha).mul (Code.get_computes l j hB hb)

theorem direct_work (h w q : ℕ) :
    (direct h w q).work ≤ h * (w * (15*q+7) + 8) + 3 := by
  apply matrix_work (c:=15*q+2)
  exact fun _ _ => sum_work (c:=11) fun _ => le_rfl


def cutoff : ℕ := 64

/-- The second alternative is a thunk. In the direct branch no
instruction for the recursive product is even constructed. -/
def dispatch (h w q : ℕ) (big : Unit → Product h w q) : Product h w q :=
  if h ≤ cutoff ∧ w ≤ cutoff ∧ q ≤ cutoff
  then (direct h w q).charge 8
  else (big ()).charge 8

def reserve := cutoff * (cutoff * (15*cutoff+7) + 8) + 3 + 8 +
  directW cutoff cutoff cutoff

theorem dispatch_valid {u H : ℕ} {big : Unit → Product h w q}
    (hv : MM.Valid (big ()).code u H) :
    let p := dispatch h w q big
    ∃ v, MM.Valid p.code v (H+cutoff) ∧ p.work+v ≤ (big ()).work+u+reserve := by
  dsimp only [dispatch]
  split
  next ht =>
    obtain ⟨hh,hw,hq⟩ := ht
    refine ⟨_,(direct_valid h w q).weaken le_rfl (hq.trans (Nat.le_add_left ..)),?_⟩
    change (direct h w q).work + 8 + directW h w q ≤ _
    refine le_trans ?_ (Nat.le_add_left reserve _)
    unfold reserve directW Code.matCost
    have h := direct_work h w q
    refine (Nat.add_le_add_right (Nat.add_le_add_right h 8) _).trans ?_
    gcongr
  next =>
    refine ⟨u,hv.weaken le_rfl (Nat.le_add_right ..),?_⟩
    change (big ()).work + 8 + u ≤ _
    have : 8 ≤ reserve := by unfold reserve;omega
    omega

end Rank2.UniformMM

