import NR53.Leaders
import NR53.Compress
import NR53.Budget

/-! Raw array form of the first strong dictionary. -/
set_option autoImplicit false
namespace NR53.Legs
section
variable {F : Type} [Field F] [DecidableEq F] {e : ℕ}

def cell (A : Grid F) (q : Mem ℕ) (j k : ℕ) :=
  let i := k / 2
  change (A (q i) (2*i)) (A (q i) (2*i+1)) (A j (2*i)) (A j (2*i+1))
    (decide (k%2 = 1))

def colVal (w u : Mem ℤ) (q : Mem ℕ) (k : ℕ) :=
  let i := k / 2
  if k%2 = 1 then 2*w i - 2*u (q i) else 2*u (q i)

def make (x : Data F) (q : Mem ℕ) : Result F :=
  (rectangle x.1.rows (2*x.1.pairs) (cell x.1.2.1 q),
    tab 0 x.1.rows (fun i => 0-2*x.2 i),
    tab 0 (2*x.1.pairs) (colVal x.1.2.2 x.2 q))

def beginTable (x : Data F) := make x (leaders x)

def Correct (x : Data F) (y : Result F) :=
  Axial x.1.matrix x.1.weight (asMat x.1.rows x.1.pairs y.1)
    (fun i => y.2.1 i.val) (fun j => y.2.2 (2*j.1.val+leg j.2)) ∧
  (∀ i : Fin x.1.rows, y.2.1 i.val = -(2*x.2 i.val))

theorem correct (x : Data F) (D : Prices x.1.rows e) (pos : 0 < x.1.rows)
    (eq : ∀ i, D.price i = x.2 i.val) (w : Weak x.1.matrix x.1.weight D) :
    Correct x (beginTable x) := by
  obtain ⟨q,l,h⟩ := leader x D pos eq
  have bnd (i : Fin x.1.pairs) (b : Bool) : 2*i.val + leg b < 2*x.1.pairs := by
    unfold leg; split <;> omega
  have m : asMat x.1.rows x.1.pairs (beginTable x).1 = table x.1.matrix q := by
    ext j z
    rcases z with ⟨i,b⟩
    simp only [asMat,Matrix.of_apply,beginTable,make,rectangle,tab_in _ _ j.isLt,
      tab_in _ _ (bnd i b),cell,table,Input.matrix,h]
    rw [show (2*i.val + leg b)/2 = i.val by unfold leg; split <;> omega,
      show decide ((2*i.val + leg b)%2 = 1) = b from by
        cases b <;> simp [leg,Nat.add_mod]]
    rfl
  have a : (fun i : Fin x.1.rows => (beginTable x).2.1 i.val) = rowPrice D := by
    funext i
    simp [beginTable,make,rowPrice,eq]
  have b : (fun z : Fin x.1.pairs × Bool => (beginTable x).2.2 (2*z.1.val+leg z.2)) =
      price D x.1.weight q := by
    funext ⟨i,b⟩
    simp only [beginTable,make,tab_in _ _ (bnd i b),colVal,price,Input.weight,eq,h]
    rw [show (2*i.val + leg b)/2 = i.val by unfold leg; split <;> omega]
    cases b <;> simp [leg,Nat.add_mod]
  unfold Correct
  refine ⟨?_,fun i => (congrFun a i).trans (by simp [rowPrice,eq])⟩
  rw [m,a,b]
  exact entry w l

end

/-! Linear work per input entry for the W.5 initialization.
The row search is performed once per pair and saved in memory. -/
section
variable {I : Type*} {X F : Type} [Field F] [DecidableEq F]

theorem fixed_first {a u : X → F} (ha : Fixed F a) (hu : Fixed F u) :
    Fixed F (fun x => first (a x) (u x)) :=
  hu.div (Fixed.by_test ha.isZero (.lit 1) ha)

theorem fixed_change {a b u v : X → F} {t : X → Bool}
    (ha : Fixed F a) (hb : Fixed F b) (hu : Fixed F u) (hv : Fixed F v) (ht : Fixed F t) :
    Fixed F (fun x => change (a x) (b x) (u x) (v x) (t x)) := by
  have l := fixed_first ha hu
  have r := fixed_first hb hv
  exact Fixed.by_test ha.isZero (ht.branch (hu.sub (ha.mul r)) r)
    (ht.branch (hv.sub (hb.mul l)) l)

abbrev Stage (F : Type) := Data F × Mem ℕ

theorem fixed_cell :
    Fixed F (fun z : (Stage F × ℕ) × ℕ =>
      cell z.1.1.1.1.2.1 z.1.1.2 z.1.2 z.2) := by
  have z := Fixed.var (F := F) (X := (Stage F × ℕ) × ℕ)
  have i := z.snd.quot (.num 2)
  have k := (Fixed.num 2).times i
  have a := z.fst.fst.fst.fst.snd.fst
  have top := a.get (z.fst.fst.snd.get i)
  have bot := a.get z.fst.snd
  exact fixed_change (top.get k) (top.get (k.inc (.num 1))) (bot.get k)
    (bot.get (k.inc (.num 1))) ((z.snd.rem (.num 2)).eq (.num 1))

theorem fixed_col :
    Fixed F (fun z : Stage F × ℕ =>
      colVal z.1.1.1.2.2 z.1.1.2 z.1.2 z.2) := by
  have z := Fixed.var (F := F) (X := Stage F × ℕ)
  have i := z.snd.quot (.num 2)
  have w := (z.fst.fst.fst.snd.snd.get i)
  have u := (z.fst.fst.snd.get (z.fst.snd.get i))
  exact Fixed.by_test ((z.snd.rem (.num 2)).eq (.num 1))
    (((Fixed.num 2).scale w).minus ((Fixed.num 2).scale u)) ((Fixed.num 2).scale u)

def time (x : Data F) : ℝ := ((x.1.rows : ℝ)+1)*(2*x.1.pairs+1:ℝ)

theorem paid_entry (a : I → Data F) :
    Paid F a (fun i => beginTable (a i)) (fun i => time (a i)) := by
  let T := fun i => time (a i)
  have ht : Budget T := by
    intro i
    unfold T time
    exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have q := paid_leaders a ht (by
    intro i; unfold T time
    nlinarith [Nat.cast_nonneg (α := ℝ) (a i).1.rows, Nat.cast_nonneg (α := ℝ) (a i).1.pairs])
  let b := fun i => (a i,leaders (a i))
  have x := Fixed.var (F := F) (X := Stage F)
  have y := Fixed.var (F := F) (X := Stage F × ℕ)
  have r := x.fst.fst.fst.fst
  have n := (Fixed.num 2).times x.fst.fst.fst.snd
  have h (i) : ((a i).1.rows:ℝ) ≤ T i ∧ ((2*(a i).1.pairs:ℕ):ℝ) ≤ T i ∧
      ((a i).1.rows:ℝ)*((2*(a i).1.pairs:ℕ):ℝ) ≤ T i := by
    unfold T time
    push_cast
    have nr := Nat.cast_nonneg (α := ℝ) (a i).1.rows
    have np := Nat.cast_nonneg (α := ℝ) (a i).1.pairs
    constructor <;> [nlinarith; constructor <;> nlinarith]
  have mat := r.payRect n fixed_cell b ht h
  have row := r.payTab (.int 0)
    ((Fixed.int 0).minus ((Fixed.num 2).scale (y.fst.fst.snd.get y.snd))) b ht
    (fun i => (h i).1)
  have col := n.payTab (.int 0) fixed_col b ht (fun i => (h i).2.1)
  exact (Paid.input.pair q).seq (mat.pair (row.pair col))

end

end NR53.Legs
