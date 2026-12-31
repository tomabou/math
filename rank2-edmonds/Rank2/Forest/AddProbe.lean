import Rank2.OnlineLocal.Sum
import Rank2.Forest.Renewal
import Rank2.Forest.ReplaceRows

/-! Sparse insertion and two inexpensive vector updates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Expansion
open Internal Code Run
open scoped Classical

variable {m p n c w h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {R : EntryTable m p K} {e : Fin n → Fin p}
    {v : Probe p K} {g : Gauge K} {a : Fin n → K} {y : K}
    {A : Wire} {x : A K}
    {r : Code A (Mat (Line m) (Fin n))} {V : Code A (Mat (Fin p) Unit)}
    {W : Code A (Point n)} {Y : Code A Scalar}
    {b : Bank A (Line m) Unit}

def insert (e : Fin n → Fin p) (W : Code A (Point n)) : Bank A (Fin p) Unit :=
  fun i _ => if t : ∃ j, e j = i then .atIdx W t.choose else .lit false

theorem inserted (he : Function.Injective e) (ha : Cost g W x a 0 c) :
    Delivers g (insert e W) x (Space.insert e (vector a)) 2 (c+2) := by
  intro i j
  cases j
  rw [Space.insert_val he]
  unfold insert
  split
  · next t =>
    have hh := ha.get t.choose
    exact (Gives.mk hh.run hh.low).weaken le_rfl (by omega)
  · exact (Gives.zero g x).weaken (by decide) (by omega)

def images (r : Code A (Mat (Line m) (Fin n))) (W : Code A (Point n)) :
    Bank A (Line m) Unit :=
  fun i _ => .fixedSum fun j => .mul (Code.get r i j) (.atIdx W j)

def mulH (n c h : ℕ) := n*(h+c+5)+2

theorem imaged (hr : Reads g r x (R.submatrix id e) 0 h)
    (hl : Small g h (R.submatrix id e)) (ha : Cost g W x a 0 c) :
    Delivers g (images r W) x (R.submatrix id e * vector a) (n*8+1) (mulH n c h) := by
  have hw : Delivers g (fun i _ => Code.atIdx W i) x (vector a) 2 c :=
    fun i _ => ⟨(ha.get i).run,(ha.get i).low⟩
  intro i k
  rw [Matrix.mul_apply]
  have hh := Gives.fixedSum fun j => (Delivers.read hr hl i j).mul (hw j k)
  rw [Fintype.card_fin] at hh
  exact hh

abbrev Columns (m p : ℕ) := Both (Mat (Fin p) Unit) (Mat (Line m) Unit)

/-- Update the distinguished vector directly at the requested addresses. -/
def augmented (e : Fin n → Fin p) (V : Code A (Mat (Fin p) Unit))
    (W : Code A (Point n)) (Y : Code A Scalar) : Code A (Mat (Fin p) Unit) :=
  ReplaceRows.replace e V fun i =>
    .tab fun _ => .add (Code.get V (e i) ()) (.mul Y (.atIdx W i))

theorem augmented_ok (he : Function.Injective e) (hv : Reads g V x v 0 h) (hv' : Small g h v)
    (ha : Cost g W x a 0 c) (hy : Gives g Y x y 0 c) :
    Reads g (augmented e V W Y) x (v + y • Space.insert e (vector a))
      (matCost p 1 8) (h+(c+(c+2)+2)+3) := by
  have hn : n ≤ p := by simpa using Fintype.card_le_of_injective _ he
  have hr : Meets (V.run (height g) x) (fun i j => v i j) 0 h := hv
  refine (ReplaceRows.replaced (e:=e) (q:=fun i =>
    Code.tab fun _ : Unit => .add (Code.get V (e i) ()) (.mul Y (.atIdx W i)))
    (w:=10) (t:=h+(c+(c+2)+2)+3) (v:=fun i j => (v + y • Space.insert e (vector a)) i j)
    (hr.weaken le_rfl (by omega)) ?_ ?_).weaken (Nat.mul_le_mul_right _ hn) le_rfl
  · intro i
    have hh : Gives g (.atIdx W i) x (a i) 2 c := ⟨(ha.get i).run,(ha.get i).low⟩
    have hp := ((Delivers.read hv hv' (e i) ()).add (hy.mul hh)).meets
    refine Code.tab_meets (w:=8) ?_
    intro j
    cases j
    rw [Matrix.add_apply,Matrix.smul_apply,Space.insert_val he,
      dite_eq_left (show ∃ k, e k = e i from ⟨i,rfl⟩)]
    have hs (h : ∃ k, e k = e i) : h.choose = i := he h.choose_spec
    rw [hs]
    exact hp.weaken le_rfl (by omega)
  · intro i hi
    change ¬∃ j, e j = i at hi
    funext j
    cases j
    rw [Matrix.add_apply,Matrix.smul_apply,Space.insert_val he,dite_eq_right hi,smul_zero,add_zero]

def columns (e : Fin n → Fin p) (r : Code A (Mat (Line m) (Fin n)))
    (V : Code A (Mat (Fin p) Unit)) (b : Bank A (Line m) Unit)
    (W : Code A (Point n)) (Y : Code A Scalar) : Code A (Columns m p) :=
  .pair (augmented e V W Y)
    (matrix (Bank.add b (Bank.scale Y (images r W))))

def additionW (m p n w : ℕ) :=
  matCost p 1 8 + matCost (m*2) 1 (w+(n*8+3))

def additionH (n c h : ℕ) :=
  max (h+(c+(c+2)+2)+3) (h+(c+mulH n c h+2)+3)

theorem columns_ok (he : Function.Injective e) (hr : Reads g r x (R.submatrix id e) 0 h)
    (hl : Small g h (R.submatrix id e)) (hv : Reads g V x v 0 h) (hv' : Small g h v)
    (hb : Delivers g b x (R*v) w h)
    (ha : Cost g W x a 0 c) (hy : Gives g Y x y 0 c) :
    let v' := v + y • Space.insert e (vector a)
    Meets ((columns e r V b W Y).run (height g) x) (v',R*v') (additionW m p n w)
      (additionH n c h) := by
  have hh := augmented_ok he hv hv' ha hy
  have ht := (hb.add ((imaged hr hl ha).scale hy)).pack
  simp only [Line,Fintype.card_fin,Fintype.card_prod,Fintype.card_unit] at ht
  rw [Nat.zero_add] at ht
  dsimp only
  rw [Matrix.mul_add,Matrix.mul_smul,Space.insert_apply]
  exact pair_meets hh ht

end Rank2.Forest.Expansion
