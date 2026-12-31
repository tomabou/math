import Rank2.Forest.CanvasRead

/-! Updating retained complementary strips by short inner products.
A missing cell is read once from the current lazy matrix. The sum
of the actual per-cell charges controls the packed array write. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Canvas
open Internal Space Matrix Code Run Charge
open scoped Classical

theorem row_fee {J : Type} [DecidableEq J] (S T : Finset J) (f : J → ℕ)
    (d w : ℕ) (hh : ∀ i ∈ T, f i ≤ if i ∈ S then d else w) :
    (∑ i : ↥T, (f i.val+2)) ≤ T.card*(d+2) + (T \ S).card*w := by
  have he := Finset.sum_le_sum (s := T) (f := fun i => f i+2)
    (g := fun i => d+2+(if i ∉ S then w else 0)) (fun i hi => by
      have h := hh i hi
      by_cases h' : i ∈ S <;> simp [h'] at h ⊢ <;> omega)
  have hs : T.filter (fun i => i ∉ S) = T \ S := by ext; simp
  rw [Finset.sum_subtype T (p := fun i => i ∈ T) (fun _ => Iff.rfl)
    (fun i => f i+2)] at he
  apply he.trans
  rw [Finset.sum_add_distrib,←Finset.sum_filter,hs,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact le_rfl

variable {m p h w t : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Fintype J]
    [Field K] [DecidableEq K]
    {A D D' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {l : Stands D Y e} {u : Stands D' Z (Sum.elim e q)} {r : Renovate Y Z e q}
    {g : Gauge K} {x : A K} {C M : Mid m K} {b : Display A Y}
    {L : Matrix (Line m) J K} {R : Matrix J (Line m) K}
    {a : Bank A (Line m) J} {c : Bank A J (Line m)}
    {y : Bank A (Line m) (Line m)}

def cellFrom (o : Z.nodes → Option Y.nodes) (l : Stands D Y e) (b : Display A Y)
    (a : Bank A (Line m) J) (c : Bank A J (Line m)) (y : Bank A (Line m) (Line m))
    (j : Z.nodes) (i : Site m) : Code A Scalar :=
  if i ∈ region l (o j) then
    .add (b (o j) i.1 i.2) (Bank.mul a c i.1 i.2)
  else y i.1 i.2

def patchFrom (o : Z.nodes → Option Y.nodes) (l : Stands D Y e) (u : Stands D' Z (Sum.elim e q))
    (b : Display A Y) (a : Bank A (Line m) J) (c : Bank A J (Line m))
    (y : Bank A (Line m) (Line m)) : Code A (ArrayW u) :=
  .tab fun z => cellFrom (Z:=Z) o l b a c y z.1 z.2.val

def cell (r : Renovate Y Z e q) (l : Stands D Y e) (b : Display A Y)
    (a : Bank A (Line m) J) (c : Bank A J (Line m)) (y : Bank A (Line m) (Line m))
    (j : Z.nodes) (i : Site m) : Code A Scalar :=
  if i ∈ region l (r.source j) then
    .add (b (r.source j) i.1 i.2) (Bank.mul a c i.1 i.2)
  else y i.1 i.2

def patch (r : Renovate Y Z e q) (l : Stands D Y e) (u : Stands D' Z (Sum.elim e q))
    (b : Display A Y) (a : Bank A (Line m) J) (c : Bank A J (Line m))
    (y : Bank A (Line m) (Line m)) : Code A (ArrayW u) :=
  .tab fun z => cell r l b a c y z.1 z.2.val

def cellCost (k : ℕ) := 4+(k*(4+(4+1)+1)+1+1)
def cellPeak (k h : ℕ) := h+(k*(h+h+2+3)+2)+3

omit [Fintype T] in
theorem cell_meets (r : Renovate Y Z e q)
    (hb : Shows g b x l C h)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hy : Delivers g y x M w h) (hm : M = C+L*R) (j : Z.nodes) (i : Site m) :
    Meets ((cell r l b a c y j i).run (height g) x) (M i.1 i.2)
      (if i ∈ region l (r.source j) then cellCost (Fintype.card J) else w)
      (cellPeak (Fintype.card J) h) := by
  unfold cell
  split
  · next he =>
    rw [hm]
    exact ((hb _ _ he).add (ha.mul hc _ _)).meets
  · exact (hy _ _).meets.weaken le_rfl (by unfold cellPeak; omega)

def patchW (m n v t w k : ℕ) := bill m n v t w (cellCost k)

theorem patched (r : Renovate Y Z e q)
    (hw : ∀ j, (requested u (some j) \ requested l (r.source j)).card ≤ t)
    (hb : Shows g b x l C h)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hy : Delivers g y x M w h) (hm : M = C+L*R) :
    Meets ((patch r l u b a c y).run (height g) x) (packed u M)
      (patchW m (Fintype.card (I ⊕ T)) (added Y Z + number (rise Y Z))
        t w (Fintype.card J)) (cellPeak (Fintype.card J) h) := by
  have he := cell_meets r hb ha hc hy hm
  rw [patch,run]
  refine ⟨funext fun z => (he z.1 z.2.val).1,?_,Finset.sup_le fun i _ =>
    (he i.1 i.2.val).2.2⟩
  simp only [Run.tab,Cells,Fintype.sum_sigma]
  apply le_trans _ (billed r l u w (cellCost (Fintype.card J)) hw)
  refine Finset.sum_le_sum fun j _ => ?_
  exact row_fee _ _ (fun i => ((cell r l b a c y j i).run (height g) x).work)
    _ _ (fun i _ => (he j i).2.1)

end Rank2.Forest.Canvas
