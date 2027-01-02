import NR15.Flag.StaticRank

/-! The same interval counts apply to every local restriction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


variable {x : Book F} (u : Census x)

include u
theorem light (v : t < w) (q : w*k+w ≤ depth x) :
    #(Loom.edges (input (x,w,k)) t) ≤ mass x (w*k+t) := by
  let z : Page F := (x,w,k)
  let f := fun i => u.rank (w*k+t) ((targets z).2 i)
  have b (i) (e : i < Loom.rows (input z)) :
      f i < (listAt x (w*k+t)).1 ∧
      (listAt x (w*k+t)).2 (f i) = (targets z).2 i :=
    u.locate _ _ (surviving (listed (z:=z) e) t v)
  refine Loom.sparse (x:=input z) (z:=original x (w*k+t)) (f:=f)
    (fun i e => (b i e).1) ?_ ?_
  · intro i j h e
    have m : i < (targets z).1 := h.trans e
    apply persists u (surviving (listed (z:=z) m)) (surviving (listed (z:=z) e)) v
    have p : w*k < depth x := by omega
    have d : 0 < w := by omega
    change u.rank (w*k) ((targets (x,w,k)).2 i) < u.rank (w*k) ((targets (x,w,k)).2 j)
    rw [initial u p d m,initial u p d e]
    exact earlier (z:=menu z) h e
  intro i e
  rw [port (z:=z) v e]
  change _ = (choice x (w*k+t) ((listAt x (w*k+t)).2 (f i))).1
  rw [(b _ e).2]
  rfl

theorem intervals (q : w*k+w ≤ depth x) :
    Loom.intervals (input (x,w,k)) ≤ ∑ t ∈ range w, mass x (w*k+t) :=
  sum_le_sum fun _ p => light u (mem_range.mp p) q

end NR15.Flag.Static
