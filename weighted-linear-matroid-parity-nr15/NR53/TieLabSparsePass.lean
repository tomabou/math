import NR53.TieLabSparseOperator

/-! Apply either orientation of one block to a rectangular display. The inverse simply negates its summed coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Sparse
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}
open Wedge.Spin.Fold Branched.Reduce
variable {xs ys : List (Slip F (Fin n))} {z₀ : Reduce.Peel.State F}
  {γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {b₀ : Slip F (Fin n)} {l₀ : X}
  {G : Matrix (Fin n) (Fin n) F} {mp : Mem (ℕ × F × F)} {g : Fin n → Y}
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table} {init π' p' : Fin n → ℤ} {κ' : Replace.Packet F}
  {G' : Matrix (Fin n) (Fin n) F} {fees' : Mem ℤ}
open Gauge Retie Observed Branched.Refill
variable {ι : Type*} {t : ι → ℝ} {n₀ a₀ : ι → ℕ}
  {vs : Fast.Ranges} {f : Fin n → F × F} {w : Mem F} {δ : ℝ}

section
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}

def movement (y : Refill.File F) (vs : Fast.Ranges) (h : Bool) (k : ℕ) : Diagonal F :=
  tab (0,0,0) y.width fun i => (Fast.peak y (tip vs.1 k),1,
    if h then 0 - atBlock y vs k i else atBlock y vs k i)

def applyAt (y : Refill.File F) (vs : Fast.Ranges) (h : Bool) (k : ℕ) (c : Display F) :=
  shift (movement y vs h k) c

theorem shear_pair (s : Fin n) (x : Fin n → F) :
    byPair (fun _ => s) (fun i => (1,x i)) = changeAt s x := by
  ext i j
  simp [byPair,changeAt,Matrix.vecMulVec_apply,axis,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem shear_side (p : ∀ i, x i ≠ 0 → color i = color s) :
    Preserves (changeAt s x) color color := by
  intro i j h
  by_cases l : i = j
  · rw [l]
  have g : x i ≠ 0 := by
    intro e
    exact h (by simp [changeAt,Matrix.vecMulVec_apply,Matrix.one_apply_ne l,e])
  have v : j = s := by
    by_contra e
    exact h (by simp [changeAt,Matrix.vecMulVec_apply,Matrix.one_apply_ne l,Pi.single_eq_of_ne e])
  rw [v]
  exact p i g

namespace Listed
variable (g₀ : Listed n a y vs) (e : k < vs.1.1)
include g₀ e

theorem movement_at (h : Bool) :
    Holds (movement y vs h k) (fun _ => pivotAt n y vs k)
      (fun i => (1,(if h then -column n y vs k else column n y vs k) i)) := by
  intro i
  rw [movement,tab_in _ _ (i.isLt.trans_eq g₀.width.symm),g₀.at_block e,
    g₀.pivot _ (g₀.good.partition.room e),zero_sub]
  cases h <;> rfl

theorem go (v : Displays a K x c) :
    Displays a (transport (operator n y vs k) K) (operator n y vs k *ᵥ x)
      (applyAt y vs false k c) := by
  rw [operator,← shear_pair]
  exact v.shifted (g₀.movement_at e false) (by
    rw [shear_pair]
    exact shear_side (g₀.side e))

theorem back (v : Displays a K x c) :
    Displays a (transport (operator n y vs k)⁻¹ K) ((operator n y vs k)⁻¹ *ᵥ x)
      (applyAt y vs true k c) := by
  rw [operator,invert_change (g₀.clear e),← shear_pair]
  exact v.shifted (g₀.movement_at e true) (by
    rw [shear_pair]
    exact shear_side (fun i b => g₀.side e i (by simpa using b)))

end Listed

end

/-! Building a complete sparse operator requires one pass over the axes, independently of the number of records in its block. -/
section

abbrev Update (F : Type) := (Fast.Input F × Bool × ℕ) × Display F

def update (t : Update F) := applyAt t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2

variable {X₀ : Type} {y₀ : X₀ → Refill.File F} {vs₀ : X₀ → Fast.Ranges}
  {k₀ i₀ : X₀ → ℕ}

theorem fix_atBlock (x : Fixed F y₀) (v : Fixed F vs₀) (k : Fixed F k₀)
    (i : Fixed F i₀) : Fixed F (fun z => atBlock (y₀ z) (vs₀ z) (k₀ z) (i₀ z)) := by
  have p := (v.snd.snd.get k).get i
  have a := (v.fst.snd.get k).snd
  have b := (v.fst.snd.get (k.inc (.num 1))).snd
  exact (p.lt a).by_test (.lit 0) ((p.lt b).by_test (Fast.fixed_delta x p i) (.lit 0))

theorem pay_move (X : ι → Update F) (s : ∀ i, (X i).1.1.1.width = (X i).2.1.1) :
    Paid F X (fun i => update (X i)) (fun i => areaCost (X i).2.1.1 (X i).2.1.2) := by
  let T := fun i => areaCost (X i).2.1.1 (X i).2.1.2
  have b : Budget T := fun _ => (area_room _ _).1
  have x := Fixed.var (F:=F) (X:=Update F)
  have y := Fixed.var (F:=F) (X:=Update F × ℕ)
  have t := y.fst.fst
  have k := t.snd.snd
  have u := t.fst.fst
  have v := t.fst.snd
  have p := Fast.fixed_peak u (fixed_tip v.fst k)
  have r := fix_atBlock u v k y.snd
  have d := p.pair ((Fixed.lit 1).pair (t.snd.fst.branch ((Fixed.lit 0).sub r) r))
  have n := x.fst.fst.fst.fst.fst.snd.fst.fst.fst
  have q := n.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0))) d X b
    (fun i => by change ((X i).1.1.1.width:ℝ) ≤ _;rw [s];exact (area_room _ _).2.1)
  exact (q.pair (x.snd.paid X b)).seq (pay_shift _)

end

/-! Scan the compressed list forwards to apply the inverse basis and backwards to apply the basis. Iteration is paid at the actual number of intervals. -/
def turnAt (h : Bool) (m k : ℕ) := if h then k else m-1-k

def traverse (y : Refill.File F) (vs : Fast.Ranges) (h : Bool) (m : ℕ) (c : Display F) :=
  scan c fun k => applyAt y vs h (turnAt h m k)

def pass (t : Update F) :=
  traverse t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2 t.1.2.2

theorem sameSize (t : Update F) (k : ℕ) :
    (traverse t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2 k).1 = t.2.1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem pay_pass (X : ι → Update F) (s : ∀ i, (X i).1.1.1.width = (X i).2.1.1)
    (b : Budget t) (r : ∀ i, ((X i).1.2.2:ℝ)*areaCost (X i).2.1.1 (X i).2.1.2 ≤ t i) :
    Paid F X (fun i => pass (X i)) t := by
  let U := fun i => areaCost (X i).2.1.1 (X i).2.1.2
  let m := fun i => (X i).1.2.2
  let f := fun i => traverse (X i).1.1.1 (X i).1.1.2 (X i).1.2.1 (m i) (X i).2
  have y := Paid.input (F:=F) (a:=X) (T:=t)
  have l : Budget U := fun _ => (area_room _ _).1
  refine Paid.loop (s:=f) (n:=m) b l 1
    (fun i => by rw [Nat.cast_one,one_mul];exact r i) y.fst.snd.snd y.snd ?_
  let A := fun j : Tick m => ((X j.1,j.2.val),f j.1 j.2.val)
  let B : Tick m → Update F := fun j =>
    (((X j.1).1.1,(X j.1).1.2.1,turnAt (X j.1).1.2.1 (m j.1) j.2.val),f j.1 j.2.val)
  have v := Fixed.var (F:=F) (X:=(Update F × ℕ) × Display F)
  have h := v.fst.fst.fst
  have z := h.snd.fst.branch v.fst.snd ((h.snd.snd.dec (.num 1)).dec v.fst.snd)
  have u : Paid F A B (fun j => U j.1) :=
    ((h.fst.pair (h.snd.fst.pair z)).pair v.snd).paid A (fun j => l j.1)
  have w (j : Tick m) : (B j).2.1 = (X j.1).2.1 := sameSize _ _
  exact u.seq ((pay_move B (fun j => (s j.1).trans (congrArg Prod.fst (w j)).symm)).mono
    (fun j => by rw [w]))

theorem pass_room (n a m : ℕ) (l : m ≤ 4*a+2) :
    (m:ℝ)*areaCost n a ≤ 5*Observed.rate n a := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    (zero_le_one.trans (area_room n a).1)).trans ?_
  unfold areaCost Observed.rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

/-! Exact action of a pass on the stored source and all contacts. Reversing block order gives the dual action, reversing the shear sign gives its inverse. -/
section
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}

section

theorem reverse_at (y : Refill.File F) (vs : Fast.Ranges) (m : ℕ) (c : Display F) (k : ℕ) :
    traverse y vs false (m+1) c (k+1) =
    traverse y vs false m (applyAt y vs false m c) k := by
  induction k with
  | zero =>
    change applyAt y vs false (turnAt false (m+1) 0) c = _
    simp only [turnAt,Bool.false_eq_true,ite_false,Nat.add_sub_cancel,Nat.sub_zero];rfl
  | succ k ih =>
    change applyAt y vs false (turnAt false (m+1) (k+1)) _ =
      applyAt y vs false (turnAt false m k) _
    unfold traverse at ih
    rw [ih]
    have e : turnAt false (m+1) (k+1) = turnAt false m k := by
      simp only [turnAt,Bool.false_eq_true,ite_false];omega
    rw [e]

theorem invert_pair {T : Matrix (Fin n) (Fin n) F} (d : IsUnit D) (g : IsUnit T) :
    (D*T)⁻¹ = T⁻¹*D⁻¹ := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mp d
  have w := (Matrix.isUnit_iff_isUnit_det _).mp g
  have b := (Matrix.isUnit_iff_isUnit_det _).mp (d.mul g)
  calc
    (D*T)⁻¹ = (D*T)⁻¹*((D*T)*(T⁻¹*D⁻¹)) := by
      rw [Matrix.mul_assoc D,← Matrix.mul_assoc T,Matrix.mul_nonsing_inv _ w,
        Matrix.one_mul,Matrix.mul_nonsing_inv _ u,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ b,Matrix.one_mul]

namespace Listed
variable (g₀ : Listed n a y vs)
include g₀

theorem regular (b : m ≤ vs.1.1) : IsUnit (blade n y vs m) := by
  induction m with
  | zero => rw [g₀.start];exact isUnit_one
  | succ m ih =>
    rw [g₀.next b]
    exact (ih (Nat.le_of_succ_le b)).mul (change_unit (g₀.clear b))

theorem direct (b : m ≤ vs.1.1) (v : Displays a K x c) :
    Displays a (transport (blade n y vs m) K) (blade n y vs m *ᵥ x)
      (pass (((y,vs),false,m),c)) := by
  induction m generalizing K x c with
  | zero => rw [g₀.start,transport_one,Matrix.one_mulVec];exact v
  | succ m ih =>
    change Displays _ _ _ (traverse y vs false (m+1) c (m+1))
    rw [reverse_at,g₀.next b,← transport_comp,← Matrix.mulVec_mulVec]
    exact ih (Nat.le_of_succ_le b) (g₀.go b v)

theorem inverse (b : m ≤ vs.1.1) (v : Displays a K x c) :
    Displays a (transport (blade n y vs m)⁻¹ K) ((blade n y vs m)⁻¹ *ᵥ x)
      (pass (((y,vs),true,m),c)) := by
  induction m with
  | zero =>
    have w : (1 : Matrix (Fin n) (Fin n) F)⁻¹ = 1 := by
      simpa only [Matrix.one_mul] using Matrix.mul_nonsing_inv (1 : Matrix (Fin n) (Fin n) F)
        (by rw [Matrix.det_one];exact isUnit_one)
    rw [g₀.start,w,transport_one,Matrix.one_mulVec];exact v
  | succ m ih =>
    have d : IsUnit (operator n y vs m) := change_unit (g₀.clear b)
    have h := Nat.le_of_succ_le b
    rw [g₀.next b,invert_pair (g₀.regular h) d,← transport_comp,← Matrix.mulVec_mulVec]
    exact g₀.back b (ih h)

end Listed

end

/-! Retain the partner address of each axis through repeated pair reductions. Compose the two coefficients with the old pair matrix. -/
section

def pairInit (F : Type) [Field F] (n : ℕ) (partner : Mem ℕ) : Diagonal F :=
  tab (0,0,0) n fun i => (partner i,1,0)

def combine (n : ℕ) (u w : Diagonal F) : Diagonal F :=
  tab (0,0,0) n fun i =>
    let j := (u i).1
    let v := (w i).2
    (j,v.1*(u i).2.1 + v.2*(u j).2.2,v.1*(u i).2.2 + v.2*(u j).2.1)

def Adjacent (τ : Reprice.Task X n) (partner : Mem ℕ) :=
  ∀ i : Fin n, partner i.val = (peer τ i).val

structure GaugeAt (τ : Reprice.Task X n) (u : Diagonal F)
    (G : Matrix (Fin n) (Fin n) F) : Prop where
  partner : Adjacent τ (fun i => (u i).1)
  action : axesMap τ u = G

theorem gauge_start (F : Type) [Field F] (t : Adjacent τ labels) :
    GaugeAt τ (pairInit F n labels) 1 := by
  have w (i : Fin n) : pairInit F n labels i.val = ((peer τ i).val,1,0) := by
    rw [pairInit,tab_in _ _ i.isLt,t]
  refine ⟨fun i => congrArg Prod.fst (w i),?_⟩
  rw [axesMap]
  have e : (fun i : Fin n => (pairInit F n labels i.val).2) = fun _ => ((1:F),0) :=
    funext fun i => congrArg Prod.snd (w i)
  rw [e,byPair_id]

variable {op : Diagonal F}

theorem GaugeAt.merge (w : GaugeAt τ op G) (u : Diagonal F) :
    GaugeAt τ (combine n op u) (axesMap τ u * G) := by
  have m (i : Fin n) : (op i.val).1 = (peer τ i).val := w.partner i
  refine ⟨?_,?_⟩
  · intro i
    simp only [combine,tab_in _ _ i.isLt,m]
  rw [← w.action]
  apply Matrix.mulVec_injective
  funext v i
  rw [← Matrix.mulVec_mulVec]
  simp only [axesMap,Sparse.action,combine,tab_in _ _ i.isLt,peer_next,m]
  ring

theorem GaugeAt.shift (w : GaugeAt τ op G) (s : Twins (Recording.label τ) (tones n a))
    (v : Displays a K x c) :
    Displays a (transport G K) (G *ᵥ x) (Sparse.shift op c) := by
  have t : Holds op (peer τ) (fun i => (op i.val).2) :=
    fun i => Prod.ext (w.partner i) rfl
  rw [← w.action]
  refine v.shifted t ?_
  intro i j h
  have u := s i j (within τ _ i j h)
  change Branched.signs (rowBits n a) i = Branched.signs (rowBits n a) j at u
  cases hi : rowBits n a i <;> cases hj : rowBits n a j <;> simp_all [Branched.signs]

end

end

end NR53.Repair.Actual.Sparse
