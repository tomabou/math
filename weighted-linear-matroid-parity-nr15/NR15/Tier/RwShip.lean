import NR15.Tier.RvDock

/-! Explicit grid, trial-row and stack costs for the scheduled descent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F : Type} [Field F] [DecidableEq F] {n p j l t r T : ℕ}
  {I : Type*} {B : I → ℝ}

open Pencil
variable {X : Type} {a : X → Pencil F} {v : X → Grid F}
  {b : X → Bool} {i j : X → ℕ} {d : X → Data F}

theorem fixedEdge (u : Fixed F d) (x : Fixed F i) (y : Fixed F j) :
    Fixed F (fun z => Front.edge (d z) (i z) (j z)) := by
  unfold Front.edge
  circuit

theorem fixedPivot (f : Fixed F a) (g : Fixed F v) (h : Fixed F b)
    (x : Fixed F i) (y : Fixed F j) :
    Fixed F (fun z => pivotEntry (a z) (v z) (b z) (i z) (j z)) := by
  have k := fixed_board (fixed_cabinet f) g
  have i₀ := f.fst.fst.snd.fst.get x
  have j₀ := f.fst.fst.snd.fst.get y
  have c := fixed_coeff f h x
  have d := fixed_coeff f h y
  exact ((fixedEdge k x y).add (d.mul (fixedEdge k x j₀))).add
    (c.mul ((fixedEdge k i₀ y).add (d.mul (fixedEdge k i₀ j₀))))

theorem paid_pivot (x : I → (Pencil F × Grid F) × Bool) (h : Budget B)
    (e : ∀ i, ((x i).1.1.dims.2:ℝ) ≤ B i ∧ ((x i).1.1.dims.1:ℝ) ≤ B i ∧
      ((x i).1.1.dims.2:ℝ) * (x i).1.1.dims.1 ≤ B i) :
    Paid F x (fun i => pivot (x i).1.1 (x i).1.2 (x i).2) B := by
  have q := Fixed.var (F:=F) (X:=(Pencil F × Grid F) × Bool)
  have t := Fixed.var (F:=F) (X:=(((Pencil F × Grid F) × Bool) × ℕ) × ℕ)
  have k := q.fst.fst.fst.fst.fst
  exact k.snd.payRect k.fst (fixedPivot t.fst.fst.fst.fst t.fst.fst.fst.snd
    t.fst.fst.snd t.fst.snd t.snd) x h e

theorem paid_capped (x : I → Pencil F × ℕ) (h : Budget B)
    (e : ∀ i, ((x i).1.dims.1:ℝ) ≤ B i) :
    Paid F x (fun i => capped (x i).1 (x i).2) B := by
  have r := Fixed.var (F:=F) (X:=Pencil F × ℕ)
  have t : Fixed F (fun z : (Pencil F × ℕ) × ℕ => min (z.1.1.funds z.2) z.1.2) := by
    unfold Pencil.funds
    circuit
  have m := r.fst.fst.fst.fst.fst.payTab (.num 0) t x h e
  exact Paid.input.fst.fst.pair (m.pair Paid.input.fst.snd.snd)

theorem paid_reset (x : I → (Pencil F × Bool) × Pencil F) (h : Budget B)
    (e : ∀ i, ((x i).1.1.dims.1:ℝ) ≤ B i) :
    Paid F x (fun i => tab 0 (x i).1.1.dims.1 (fun j =>
      (x i).2.funds j - (x i).1.1.hours (x i).1.2 j)) B := by
  have q := Fixed.var (F:=F) (X:=(Pencil F × Bool) × Pencil F)
  have t := Fixed.var (F:=F) (X:=((Pencil F × Bool) × Pencil F) × ℕ)
  exact q.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    ((t.fst.snd.snd.fst.get t.snd).dec (fixed_hours t.fst.fst.fst t.fst.fst.snd t.snd)) x h e

theorem paid_move (x : I → (ℕ × ℕ) × (Pencil F × Grid F)) (h : Budget B)
    (e : ∀ i, ((x i).2.1.dims.2:ℝ) ≤ B i ∧ ((x i).2.1.dims.1:ℝ) ≤ B i ∧
      ((x i).2.1.dims.2:ℝ)*(x i).2.1.dims.1 ≤ B i)
    (g : ∀ i, ((x i).1.1:ℝ)+1 ≤ B i)
    (q : ∀ i, turnCost (x i).2.1.dims.1 (x i).1.2 ≤ B i) :
    Paid F x (fun i => move (x i).1.1 (x i).1.2 (x i).2) B := by
  have f := Paid.input (F:=F) (a:=x) (T:=B)
  have a := (f.snd.fst.pair (f.fst.seq (span_paid _ g))).seq
    (paid_capped _ h (fun i => (e i).2.1))
  have p := f.fst.snd.thenFixed (show Fixed F phase by unfold phase; circuit) h
  have r := a.pair p
  have k := (r.pair f.fst.snd).seq ((paid_take _).mono q)
  have v := (r.pair f.snd.fst).seq (paid_reset _ h (fun i => (e i).2.1))
  exact (k.fst.pair (v.pair k.snd.snd)).pair
    (((a.pair f.snd.snd).pair p).seq (paid_pivot _ h e))

def lowerCost (n d T : ℕ) := (6*(T:ℝ)+1)*turnCost n (d+7*T)

set_option maxHeartbeats 850000 in
theorem paid_descend (x : I → (Cabinet F × Grid F) × ℕ) :
    Paid F x (fun i => descend (x i).2 (x i).1.1 (x i).1.2 (6*(x i).2))
      (fun i => lowerCost (Repair.printed (x i).1.1).1.1
        (Repair.printed (x i).1.1).1.2 (x i).2) := by
  let n := fun i => (Repair.printed (x i).1.1).1.1
  let d := fun i => (Repair.printed (x i).1.1).1.2
  let T := fun i => (x i).2
  let R := fun i => 6*T i
  let U := fun i => turnCost (n i) (d i+7*T i)
  let s := fun i => descend (T i) (x i).1.1 (x i).1.2
  have u : Budget U := fun _ => turn_pos _ _
  have h : Budget (fun i => lowerCost (n i) (d i) (T i)) :=
    fun i => one_le_mul_of_one_le_of_one_le (by simp) (u i)
  have y := Fixed.var (F:=F) (X:=(Cabinet F × Grid F) × ℕ)
  refine Paid.loop (s:=s) (n:=R) h u 1 ?_
    (((Fixed.num 6).times y.snd).paid x h)
    (((fixed_seed y.fst.fst y.snd).pair y.fst.snd).paid x h) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    simp only [R,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg i)
  let args := fun j : Tick R => ((x j.1,j.2.val),s j.1 j.2.val)
  have z := Paid.input (F:=F) (a:=args) (T:=fun j : Tick R => U j.1)
  have dims (i k) : (s i k).1.dims = (n i,d i) := by
    induction k with
    | zero => rfl
    | succ _ ih => exact ih
  have t (i) := box_le (Nat.succ_pos (d i+7*T i)) (Nat.succ_pos (n i))
    (Nat.le_succ _) (Nat.le_succ _)
    (show (↑(d i+7*T i+1):ℝ)*↑(n i+1) ≤ U i by simp [U,turnCost])
  let y := fun j : Tick R => ((T j.1,j.2.val),s j.1 j.2.val)
  have e (j : Tick R) : ((y j).2.1.dims.2:ℝ) ≤ U j.1 ∧ ((y j).2.1.dims.1:ℝ) ≤ U j.1 ∧
      ((y j).2.1.dims.2:ℝ)*(y j).2.1.dims.1 ≤ U j.1 := by
    dsimp only [y]
    rw [dims]
    obtain ⟨a,b,c⟩ := t j.1
    have m : ((d j.1):ℝ) ≤ ↑(d j.1+7*T j.1) := Nat.cast_le.mpr (by omega)
    exact ⟨m.trans a,b,(mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)).trans c⟩
  have f (j : Tick R) : ((y j).1.1:ℝ)+1 ≤ U j.1 := by
    have k := j.2.isLt
    unfold R at k
    have m : T j.1 + 1 ≤ d j.1 + 7*T j.1 := by omega
    exact le_trans (by exact_mod_cast m) (t j.1).1
  have l (j : Tick R) : turnCost (y j).2.1.dims.1 (y j).1.2 ≤ U j.1 := by
    dsimp only [y]
    rw [dims]
    exact turn_mono ((Nat.le_of_lt j.2.isLt).trans (by unfold R;omega))
  have w := paid_move y (u.pull (fun j : Tick R => j.1)) e f l
  have k := ((z.fst.fst.snd.pair z.fst.snd).pair z.snd).seq w
  exact k.congr (fun _ => rfl)

end NR53.Repair.Actual.Middle.Veil

