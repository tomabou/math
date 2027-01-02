import NR53.InitLabPeriodRedo
import NR53.InitLabPeriodNumerical

/-! Tabulation takes the product of the width and the upper height budget. No column reads a hidden frame below its selected cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}

theorem pay_trimmed (z : I → ℕ × RebuildInput F) (d : I → ℕ)
    (b : Budget T) (hi : ∀ i, ∀ j < (z i).1, (z i).2.1.depths j ≤ 4*d i)
    (w : ∀ i, ((z i).1:ℝ) * ((4*d i+2:ℕ):ℝ) ≤ T i) :
    Paid F z (fun i => trimmed (z i).1 (z i).2.1 (z i).2.2) T := by
  let U := fun i => ((4*d i+2:ℕ):ℝ)
  have h : Budget U := Budget.of_nat (by intro i;omega)
  have a := Paid.input (F:=F) (a:=z) (T:=T)
  apply a.snd.snd.fst.pair
  apply Paid.tabulate (n:=fun i => (z i).1) (f:=fun i => rebuilt (z i).2.1 (z i).2.2)
    b h 1 (by simpa [U] using w) a.fst (blank_cost.paid z b)
  exact (Paid.input.snd |> fun v => Paid.input.fst.snd.pair v).seq
    (pay_rebuilt _ (fun j => h j.1)
      (fun i => Nat.cast_le.mpr ((hi i.1 i.2.val i.2.isLt).trans (by omega))))

theorem trimmed_at (a : Tables) (x : Cabinet F) (i : Fin n) :
    (trimmed n a x).2 i.val = rebuilt a x i.val :=
  tab_in _ _ i.isLt

theorem markedBound (q : Verified x C root s) (r D H : ℕ) :
    ∀ i < n, depths (tables n r D H x) i ≤ 4*D := by
  intro i u
  exact (depth_at (x:=x) (r:=r) (D:=D) (H:=H) ⟨i,u⟩).trans_le (cut_upper (q.heights ⟨i,u⟩) _)

theorem rebuilt_true (q : Verified x C root s) (v : r ≤ n)
    (b : inVirtual (tables n r D H x) i.val = true) :
    cutDepth D (x.2 i.val) < (x.2 i.val).2.1 := by
  obtain ⟨j,d,c,h⟩ := (in_virtual q v).mp b
  obtain ⟨l,w,_⟩ := q.members c.1 h
  rw [w]
  exact l

/-! The cut label read from the rebuilt stack is the original label. The new bottom index is one exactly on the virtualized axes. -/
theorem push_name (h : Pile F) (a b : ℕ) (v : F) (w : Front.Data F) (i pin : ℕ)
    (e : k ≤ h.2.1) :
    savedName (Pile.add h a b v w i) pin k = savedName h b k := by
  rcases e.eq_or_lt with rfl|r
  · simp [savedName,Pile.add]
  simp only [savedName,Pile.add,store,ite_eq_right r.ne,ite_eq_right (show k ≠ h.2.1+1 by omega)]

theorem pop_name (h : Pile F) (d pin : ℕ) (v : d+1 < h.2.1) :
    savedName (Pile.pop h) (Pile.top h).2.1 ((Pile.pop h).2.1-d) =
      savedName h pin (h.2.1-(d+1)) := by
  rw [savedName,savedName,ite_eq_right (show h.2.1-(d+1) ≠ h.2.1 by omega)]
  split
  next e =>
    have u : (Pile.pop h).2.1 = h.2.1-1 := rfl
    rw [show h.2.1-(d+1) = h.2.1-1 by omega]
    rfl
  change (h.2.2 (h.2.1-1-d)).2.1 = _
  rw [show h.2.1-1-d = h.2.1-(d+1) by omega]

theorem reroot_name (i b pin : ℕ) (v : d < h.2.1) :
    savedName (reroot i b d h) pin 1 = savedName h pin (h.2.1-d) := by
  induction d generalizing h pin with
  | zero => simp [savedName,reroot_height]
  | succ d ih =>
    rw [reroot_succ,push_name,ih _ (show d < h.2.1-1 by omega),pop_name h d pin v]
    rw [reroot_height]
    omega

def newMark (n D : ℕ) (x : Cabinet F) (a : Tables) (i : Fin n) :=
  if inVirtual a i.val then 1 else firstMark n D x i

theorem Verified.locked_start (q : Verified x C root s) (v : r ≤ n) (D H : ℕ) :
    let a := tables n r D H x
    Locked D 0 (newMark n D x a) (firstLabel n D x) (trimmed n a x) := by
  have base := first D q.heights
  dsimp only
  constructor
  · intro i
    rw [trimmed_at,rebuilt]
    split
    next b =>
      rw [depth_at]
      exact reroot_depth _ _ (q.heights i) (rebuilt_true q v b)
    exact q.heights i
  · intro i
    rw [trimmed_at,rebuilt,newMark]
    split
    next b =>
      rw [depth_at]
      exact reroot_time _ _ (q.heights i) rfl (rebuilt_true q v b)
    exact base.time i
  intro i
  rw [pointed,trimmed_at,rebuilt,newMark]
  split
  next b =>
    rw [depth_at]
    exact reroot_name _ _ _ (rebuilt_true q v b)
  exact base.pin i

end NR53.Branched.Rescan.Period
