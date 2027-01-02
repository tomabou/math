import NR15.Tier.OAUnit
/-! Store new rows after the existing suffix, in reverse order.
Each list concatenation copies only the new local part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {l a : Stack} {z : Output}

theorem cat_lists {V W : Finset ℕ}
    (p : Stack.Lists l V) (q : Stack.Lists a W) (d : Disjoint V W) :
    Stack.Lists (Stack.cat l a) (V ∪ W) := by
  refine ⟨?_,by rw [Stack.cat_len,p.2,q.2,card_union_of_disjoint d]⟩
  rw [support,Stack.cat,Stack.put_range]
  exact congrArg₂ (· ∪ ·) p.1 q.1

theorem cat_arms (p : Stack.Lists l (arms e h Y)) (q : Stack.Lists a (arms e h X))
    (u : Function.Injective e) (d : Disjoint X Y) :
    Stack.Lists (Stack.cat l a) (arms e h (X ∪ Y)) := by
  have t : arms e h (X ∪ Y) = arms e h Y ∪ arms e h X := by
    rw [arms,Wires.touched,filter_union,image_union,union_comm]; rfl
  rw [t]
  apply cat_lists p q
  apply disjoint_left.mpr
  intro i y x
  obtain ⟨j,o,rfl⟩ := mem_image.mp y
  obtain ⟨k,m,w⟩ := mem_image.mp x
  exact disjoint_left.mp d ((mem_filter.mp m).1) ((u w).symm ▸ (mem_filter.mp o).1)

def plant (z : Output) (l : Stack) (r : Local F) (n : ℕ) : Mem Stack :=
  NR53.scan z.2 (fun j b => store b (z.1 + Wires.len r.1 - 1 - j)
      (Stack.cat l (r.2 j))) n
def glue (z : Output) (l : Stack) (r : Local F) : Output :=
  (z.1 + Wires.len r.1,plant z l r (Wires.len r.1))

theorem plant_old (a : q < z.1) (m : n ≤ Wires.len r.1) :
    plant z l r n q = z.2 q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show plant z l r (n+1) = store (plant z l r n)
      (z.1 + Wires.len r.1 - 1 - n) (Stack.cat l (r.2 n)) from rfl]
    rw [store_other _ _ (by omega : q ≠ z.1 + Wires.len r.1 - 1 - n)]
    exact ih (by omega)

theorem plant_new (a : q < n) (m : n ≤ Wires.len r.1) :
    plant z l r n (z.1 + Wires.len r.1 - 1 - q) = Stack.cat l (r.2 q) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show plant z l r (n+1) = store (plant z l r n)
      (z.1 + Wires.len r.1 - 1 - n) (Stack.cat l (r.2 n)) from rfl]
    by_cases w : q = n
    · rw [w,store_same]
    rw [store_other _ _ (by omega :
      z.1 + Wires.len r.1 - 1 - q ≠ z.1 + Wires.len r.1 - 1 - n)]
    exact ih (by omega) (by omega)

theorem glue_ok (p : Shows e h B z) (q : Stack.Lists l (arms e h Y))
    (u : Function.Injective e) (s : Sent e h χ S A r) (d : Disjoint S Y) :
    Shows e h (A.map (close Y) ++ B) (glue z l r) := by
  refine ⟨by simp [glue,s.size,p.len,add_comm],?_⟩
  intro j m
  simp only [List.length_append,List.length_map] at m
  by_cases w : j < A.length
  · rw [List.getElem_append_left (by simpa),List.getElem_map]
    simp only [glue,plant_new (s.size.symm ▸ w) le_rfl]
    exact cat_arms q (s.labels j w) u (d.mono_left (s.here j w))
  rw [List.getElem_append_right (by simpa using le_of_not_gt w)]
  simp only [List.length_map]
  have k : j - A.length < B.length := by omega
  simp only [glue,plant_old (show z.1 + Wires.len r.1 - 1 - j < z.1 from
    by rw [s.size,p.len];omega) le_rfl]
  rw [show z.1 + Wires.len r.1 - 1 - j = z.1 - 1 - (j - A.length) from by
    rw [s.size,p.len];omega]
  exact p.rows _ k

end NR15.Tier.OA
