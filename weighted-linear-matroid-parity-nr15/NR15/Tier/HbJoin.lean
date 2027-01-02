import NR15.Tier.HaInflate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Phys Front NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {ι : Type*} {T : ι → ℝ}


def appendOne (f : Mem ℕ) (g : Log.Book F) (k : ℕ) (z : Log.Book F) :=
  let u := g.2 k
  push (f u.1.1) (f u.1.2) u.2 z

def extend (f : Mem ℕ) (z g : Log.Book F) := scan z (appendOne f g)

def join (f : Mem ℕ) (z g : Log.Book F) := extend f z g g.1

theorem size_join (f : Mem ℕ) (z g : Log.Book F) : (join f z g).1 ≤ z.1 + g.1 := by
  suffices ∀ k, (extend f z g k).1 ≤ z.1 + k from this _
  intro k
  induction k with
  | zero => simp [extend,scan]
  | succ k ih =>
    change (appendOne f g k (extend f z g k)).1 ≤ _
    dsimp only [appendOne,push]
    split <;> omega

theorem inflate_atom (e : Fin m ↪ Fin n) (s i : Fin m) (v : F) :
    inflate e (changeAt s (Pi.single i v)) = changeAt (e s) (Pi.single (e i) v) := by
  apply inflate_change
  · intro j
    simp [Pi.single_apply,e.injective.eq_iff]
  intro j p
  have h : j = e i := Classical.byContradiction fun b => p (Pi.single_eq_of_ne b _)
  exact ⟨_,h.symm⟩

theorem joined (p : Valid n z) (q : Valid m g) (h : ∀ i, f i.val = (e i).val) :
    Valid n (join f z g) ∧ product n (join f z g) = product n z * inflate e (product m g) := by
  suffices ∀ k ≤ g.1, Valid n (extend f z g k) ∧
      product n (extend f z g k) = product n z *
        inflate e (chain (fun j => matrix m (g.2 j)) (fun _ => True) k)
    from this _ le_rfl
  intro k b
  induction k with
  | zero =>
    change Valid n z ∧ _ = _ * inflate e 1
    rw [inflate_one,Matrix.mul_one]
    exact ⟨p,rfl⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih (Nat.le_of_succ_le b)
    obtain ⟨a,d,c⟩ := q.range k b
    let i : Fin m := ⟨_,a⟩
    let j : Fin m := ⟨_,d⟩
    have r : extend f z g (k+1) = push (e i).val (e j).val (g.2 k).2 (extend f z g k) := by
      rw [← h,← h];rfl
    rw [r,taken (A:=fun _ => True) trivial,inflate_mul,
      show matrix m (g.2 k) = changeAt i (Pi.single j (g.2 k).2) by simp [matrix,index,a,d,i,j],
      inflate_atom,push_product,v,Matrix.mul_assoc]
    exact ⟨u.push (fun z => (c (congrArg Fin.val (e.injective z.symm))).elim),rfl⟩

end NR15.Log
