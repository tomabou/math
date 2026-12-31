import Rank2.UniformDense.Fill

/-! A forward scan of a finite interval. When the state contains a
mutable vector, the loop passes its sole handle forward; no snapshot
of any earlier state remains accessible to the next iteration. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


/-- Test and jump, body handoff, two counter changes and the back edge.
The final test, branch and register return use four steps. -/
def walking (f : Fin n → α → Run α) (k r : ℕ) (e : k+r=n) (z : Run α) : Run α :=
  match r with
  | 0 => ⟨z.val,z.work+4,z.peak⟩
  | r+1 =>
    let v := f ⟨k,by omega⟩ z.val
    walking f (k+1) r (by omega) ⟨v.val,z.work+v.work+(2+4+3),max z.peak v.peak⟩
termination_by structural r

def sweep (f : Fin n → α → Run α) (a : α) : Run α :=
  walking f 0 n (by omega) (.step a 4)

def sweepW (n w : ℕ) := n*(w+9)+8

variable {f : Fin n → α → Run α} {P : ℕ → α → Prop}

private theorem walking_ok (hf : ∀ i z, P i.val z → Post (f i z) w b (P (i.val+1)))
    (k r : ℕ) (e : k+r=n) (z : Run α) (h : P k z.val) (hb : z.peak ≤ b) :
    Post (walking f k r e z) (z.work+r*(w+9)+4) b (P n) := by
  induction r generalizing k z with
  | zero =>
    rw [walking]
    exact ⟨(show k=n by omega) ▸ h,by simp,hb⟩
  | succ r ih =>
    rw [walking,Nat.succ_mul]
    let i : Fin n := ⟨k,by omega⟩
    have hv := hf i z.val h
    let v := f i z.val
    let y := Run.mk v.val (z.work+v.work+9) (max z.peak v.peak)
    refine (ih (k+1) (by omega) y hv.val (max_le hb hv.peak)).mono ?_ le_rfl
    have hw : v.work ≤ w := hv.work
    dsimp only [y]
    omega

theorem sweep_ok {x : α} (hx : P 0 x)
    (hf : ∀ i z, P i.val z → Post (f i z) w b (P (i.val+1))) :
    Post (sweep f x) (sweepW n w) b (P n) :=
  (walking_ok hf 0 _ _ (.step x 4) hx (Nat.zero_le _)).mono
    (by unfold sweepW;dsimp only [Run.step];omega) le_rfl

/-- A paid allocation, n initial stores and loop steps. -/
def clear (n : ℕ) (x : α) : Run (Vector α n) :=
  .step (Vector.replicate n x) (6*n+6)

theorem get_clear (x : α) (i : Fin n) : (clear n x).val.get i = x := by
  simp [clear,Run.step,Vector.get]

theorem get_write (x : Vector α n) (i j : Fin n) (v : α) :
    (x.set i.val v i.isLt).get j = if i=j then v else x.get j := by
  change (x.set i.val v i.isLt)[j.val] = _
  rw [Vector.getElem_set]
  simp [Vector.get,Fin.ext_iff]

end Rank2.UniformForest
