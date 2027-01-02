import NR15.WP.Sensor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

abbrev CodeIn (F X : Type) :=
  (ℕ × Heap × Journal F) × (ℕ × Mem Bool) × X × Result

abbrev Format := (ℕ × Mem Bool) × Result × Mem Bool

def finish (x : Format) := tab false x.1.1 fun j =>
  if x.1.2 j then x.2.2 j
  else decide (j = x.2.1.1-1) || decide (j = x.2.1.2-1)

theorem quick_finish : Quick F (fun x : Format => x.1.1) finish := by
  let step := fun p : Format × ℕ => if p.1.1.2 p.2 then p.1.2.2 p.2
    else decide (p.2 = p.1.2.1.1-1) || decide (p.2 = p.1.2.1.2-1)
  exact Fixed.var.fst.fst.payTab (Fixed.bit false) (show Fixed F step by unfold step; circuit)
    _ (Quick.unit _) (fun _ => le_add_of_nonneg_right zero_le_one)

variable (e : Sensor F X)
def matrixIn (x : CodeIn F X) : Lab F X :=
  ((x.1.1,x.1.2.1),x.2.1,x.2.2.1,issued x.1)

def bill (x : CodeIn F X) :=
  x.1.2.2.1*(x.1.1+1) + x.2.1.1*(x.1.1 + e.width x.2.2.1 + 1)

def retrieve (x : CodeIn F X) :=
  finish (x.2.1,x.2.2.2,(watchLab e (matrixIn x) x.2.1.1).2)

theorem quick_retrieve : Quick F (bill e) (retrieve e) := by
  have c := Quick.fixed (F:=F) (bill e) Fixed.var
  have z := c.first.after quick_issue (fun _ => Nat.le_add_right _ _)
  have u : Quick F (bill e) matrixIn :=
    (((c.first.first.pair c.first.second.first).pair
      (c.second.first.pair (c.second.second.first.pair z))))
  have j := u.after (quick_watch e) (fun _ => Nat.le_add_left _ _)
  exact (c.second.first.pair (c.second.second.second.pair j.second)).after quick_finish
    fun x => (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)

theorem correct {h k : ℕ} {q : Heap} {B : Journal F} {f : Mem Bool} {x : X}
    {res : Result} {L : List (Action F)}
    (g : DP.Open R V (e.value x)) (r : ∀ i ∈ R, i < n)
    (t : Atlas R V (e.value x)) (v : Clear k h q t) (u : Mask V f)
    (l : Lists B L) (w : t.Win a b L {res.1-1,res.2-1}) :
    ∃ P, Best R (Pair V (e.value x) a b) P ∧
      Mask P (retrieve e ((h,q,B),(n,f),x,res)) := by
  obtain ⟨P,m,y⟩ := w t (.refl _)
  refine ⟨P,m,fun i => ?_⟩
  simp only [retrieve,finish,matrixIn,watchLab,issued,v.key,l.walk]
  by_cases a : i < n
  · rw [tab_in _ _ a]
    by_cases z : i ∈ V
    · rw [ite_eq_left ((u i).mpr z)]
      exact y.2.answer g (fun j hj => r j (g.sub hj)) u z
    rw [ite_eq_right (fun h => z ((u i).mp h))]
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    have eq : i ∈ P \ V ↔ i ∈ P := by simp [z]
    rwa [y.1,mem_insert,mem_singleton] at eq
  rw [tab_out _ _ (le_of_not_gt a)]
  exact iff_of_false (by decide) (fun h => a (r _ (m.sub h)))

end Atlas
end NR15.WP
