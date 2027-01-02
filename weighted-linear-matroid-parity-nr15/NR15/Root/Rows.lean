import NR15.Root.RemapReport

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

namespace M1
open DNS DNS.Spine NR15.Run
variable {v : Seed F} {e : I → ℕ} {χ : I → Bool} {a : Address}
  {n m : ℕ} {l : Stack}

open NR53.Front NR53.Skew.Hubs
variable {D : Mem F} {E : Fin a.1.1 ≃ I} {u : Fin a.1.1 → Fin a.1.1}

abbrev Job (F : Type) := Seed F × Mem F
abbrev Layout (F : Type) := Job F × ℕ × Address

def rowGrid (z : Layout F) := tab (fun _ => 0) z.2.1 fun i =>
  tab 0 z.2.2.1.1 fun j => matrix z.1.1 (z.2.2.1.2 j) (z.2.2.1.2 i)

def rows (z : Layout F) : Request F :=
  let a := z.2.2
  (a,(a.1.1,z.2.1),tab 0 a.1.1 (fun i => a.2 (up z.1.1 (a.1.2 i))),
    rowGrid z, tab 0 a.1.1 (fun i => z.1.2 (a.1.2 i)))

theorem rows_ok (p : Spine.Stored K h e χ v) (s : Stars K h)
    (k : Graded K χ Bool.not) (w : ∃ i, MonoRow χ i f) (r : ∀ i, D (e i) = f i)
    (o : Align E h u) (b : Index a a.1.1) (d : place a = e ∘ E)
    (t : m ≤ a.1.1) (z : ∀ i : Fin a.1.1, i.val < m ↔ χ (E i) = true) :
    InputOK (hubs (o.stars s) (f ∘ E)) (rows ((v,D),m,a)).2 := by
  have y (i : Fin a.1.1) : a.1.2 i.val = e (E i) := congrFun d i
  have c : side (small a.1.1 m) = χ ∘ E := by
    ext i
    simp [side,z]
  have g (i j : Fin a.1.1) (h : i.val < m) :
      rowGrid ((v,D),m,a) i.val j.val = K (E i) (E j) := by
    simp only [rowGrid,tab_in _ _ h,tab_in _ _ j.isLt,y,p.input]
  refine ⟨rfl,t,?_,?_,?_,?_,?_⟩
  · intro i
    change tab 0 a.1.1 (fun j => a.2 (up v (a.1.2 j))) i.val = (u i).val
    rw [tab_in _ _ i.isLt,y,p.index,← o,← y]
    exact b.2 _
  · intro i j
    change (if i.val < m then rowGrid ((v,D),m,a) i.val j.val else if j.val < m then
        0 - rowGrid ((v,D),m,a) j.val i.val else 0) = K (E i) (E j)
    split
    · exact g _ _ (by assumption)
    next h =>
      split
      next h' => rw [g _ _ h',zero_sub,← s.form.entry]
      next h' =>
        have x := Bool.eq_false_iff.mpr (mt (z i).mpr h)
        have v := Bool.eq_false_iff.mpr (mt (z j).mpr h')
        exact Eq.symm (Classical.byContradiction fun r => by simpa [x,v] using k _ _ r)
  · intro i
    change tab 0 a.1.1 (fun j => D (a.1.2 j)) i.val = f (E i)
    rw [tab_in _ _ i.isLt,y,r]
  · change Graded (K.submatrix E E) (side (small a.1.1 m)) _
    rw [c]
    exact k.sub E
  obtain ⟨q,w⟩ := w
  change ∃ q, MonoRow (side (small a.1.1 m)) q (f ∘ E)
  rw [c]
  exact ⟨q,fun _ => w _⟩

end M1
end NR15.Root.Flag
