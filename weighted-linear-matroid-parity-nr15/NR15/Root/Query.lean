import NR15.Root.FactorPay

/-! Rectangular requests for old or new columns, diagonal blocks,
and rows used by the comparison engine. Repeated IDs are allowed in
either list. The value of a cell only depends on its physical IDs. -/
set_option autoImplicit false
namespace NR15.Root.Query
open NR53
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U)
variable {F : Type} [Field F] {n m q N : ℕ} {A L R : Grid F} {is js ids : Mem ℕ}

def read (n m q : ℕ) (A L R : Grid F) (is js : Mem ℕ) : Grid F :=
  let u := Chart.rightSide n q L is
  let v := FactorCode.gather q m R js
  let w := Rect.multiply u v n q m
  rectangle n m (fun i j => A (is i) (js j) - w i j)

theorem cell {i j : ℕ} (hi : i < n) (hj : j < m) :
    read n m q A L R is js i j = A (is i) (js j) - dot L R q (is i) (js j) := by
  simp only [read,rectangle_in _ hi hj,Rect.multiply_in hi hj]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Chart.rightSide,FactorCode.gather,rectangle_in _ hi k.isLt,
    rectangle_in _ k.isLt hj]

theorem shared {i j s t : ℕ} (hi : i < n) (hj : j < m) (hs : s < n) (ht : t < m)
    (r : is i = is s) (c : js j = js t) :
    read n m q A L R is js i j = read n m q A L R is js s t := by
  rw [cell hi hj,cell hs ht,r,c]

theorem from_build [DecidableEq F] {Q S : Finset (Fin N)}
    {B : Matrix (Fin N) (Fin N) F} {e : Fin q ≃ ↥Q}
    (f : FactorCode.Names ids e)
    (h : Schur.Eliminated (NR53.block N N A) Q B S)
    {i j : ℕ} (hi : i < n) (hj : j < m)
    {x y : Fin N} (hx : x ∈ S) (hy : y ∈ S) (xi : is i = x.val) (yj : js j = y.val) :
    let out := FactorCode.build N q A ids
    read n m q A out.2.1 out.2.2 is js i j = B x y := by
  dsimp only
  rw [cell hi hj,xi,yj]
  exact (FactorCode.read f h x hx y hy).symm

variable [DecidableEq F] {I : Type*} {X : Type}
  {input : I → X} {T x y z : I → ℝ} {ε : ℝ}
  {r n₀ m₀ q₀ : I → ℕ} {d : ℕ}
  {p a b : I → Grid F} {u v : I → Mem ℕ}

theorem pay_left (budget : Budget T)
    (box : ∀ i, (n₀ i:ℝ) ≤ T i ∧ (q₀ i:ℝ) ≤ T i ∧ (n₀ i:ℝ) * q₀ i ≤ T i)
    (hn : Paid F input n₀ T) (hq : Paid F input q₀ T)
    (ha : Paid F input a T) (hu : Paid F input u T) :
    Paid F input (fun i => Chart.rightSide (n₀ i) (q₀ i) (a i) (u i)) T := by
  let V := (ℕ × ℕ) × Grid F × Mem ℕ
  have h := Fixed.var (F := F) (X := V)
  have t := Fixed.var (F := F) (X := (V × ℕ) × ℕ)
  have c := (t.fst.fst.snd.fst.get (t.fst.fst.snd.snd.get t.fst.snd)).get t.snd
  exact ((hn.pair hq).pair (ha.pair hu)).seq
    (h.fst.fst.payRect h.fst.snd c _ budget box)

theorem pay_right (budget : Budget T)
    (box : ∀ i, (q₀ i:ℝ) ≤ T i ∧ (m₀ i:ℝ) ≤ T i ∧ (q₀ i:ℝ) * m₀ i ≤ T i)
    (hq : Paid F input q₀ T) (hm : Paid F input m₀ T)
    (hb : Paid F input b T) (hv : Paid F input v T) :
    Paid F input (fun i => FactorCode.gather (q₀ i) (m₀ i) (b i) (v i)) T := by
  let V := (ℕ × ℕ) × Grid F × Mem ℕ
  have h := Fixed.var (F := F) (X := V)
  have t := Fixed.var (F := F) (X := (V × ℕ) × ℕ)
  have c := (t.fst.fst.snd.fst.get t.fst.snd).get (t.fst.fst.snd.snd.get t.snd)
  exact ((hq.pair hm).pair (hb.pair hv)).seq
    (h.fst.fst.payRect h.fst.snd c _ budget box)

theorem paid (slack : 0 < ε) (pos : ∀ i, 0 < r i)
    (row : Rect.Side r n₀ x d) (col : Rect.Side r m₀ y d) (inner : Rect.Side r q₀ z d)
    (cap : ∀ i, (r i:ℝ)^(U (x i) (y i) (z i) + ε) ≤ T i)
    (log : ∀ i, (logFactor (r i):ℝ) ≤ T i)
    (hr : Paid F input r T) (hn : Paid F input n₀ T)
    (hm : Paid F input m₀ T) (hq : Paid F input q₀ T)
    (hp : Paid F input p T) (ha : Paid F input a T) (hb : Paid F input b T)
    (hu : Paid F input u T) (hv : Paid F input v T) :
    Paid F input (fun i => read (n₀ i) (m₀ i) (q₀ i) (p i) (a i) (b i) (u i) (v i)) T := by
  have bound (i) := Rect.TensorRule.pairs (row.pos i) (col.pos i) (inner.pos i)
  simp only [max_le_iff] at bound
  have budget : Budget T := fun i => (show (1:ℝ) ≤ logFactor (r i)
    by exact_mod_cast logFactor_pos _).trans (log i)
  have l := pay_left budget
    (FactorCode.cover slack pos row inner (fun i => (bound i).2.1) cap) hn hq ha hu
  have o := pay_right budget
    (FactorCode.cover slack pos inner col (fun i => (bound i).2.2) cap) hq hm hb hv
  have mul := Rect.dynamic slack pos row col inner cap log hr hn hq hm l o
  let V := (ℕ × ℕ) × Grid F × (Mem ℕ × Mem ℕ) × Grid F
  have h := Fixed.var (F := F) (X := V)
  have t := Fixed.var (F := F) (X := (V × ℕ) × ℕ)
  have z := t.fst.fst.snd
  have i := z.snd.fst.fst.get t.fst.snd
  have j := z.snd.fst.snd.get t.snd
  have c := ((z.fst.get i).get j).sub ((z.snd.snd.get t.fst.snd).get t.snd)
  exact ((hn.pair hm).pair (hp.pair ((hu.pair hv).pair mul))).seq
    (h.fst.fst.payRect h.fst.snd c _ budget
      (FactorCode.cover slack pos row col (fun i => (bound i).1) cap))

end NR15.Root.Query
