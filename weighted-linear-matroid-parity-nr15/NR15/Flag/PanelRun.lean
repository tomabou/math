import NR15.Flag.PanelPile

/-! Combining the six contributions (order accumulator, four edge
groups, and pivot) has linear cost in the area. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}


abbrev Parts (F : Type) :=
  Input F × Grid F × Grid F × Grid F × Grid F × Grid F × Grid F

def pieces (x : Input F) (m : ℕ) : Parts F :=
  (x,(pile x (m+1)).2,result (priced x 2),result (priced x 3),result (priced x 4),
    result (priced x 5),result (priced x 1))

def merge (z : Parts F) (i j : ℕ) :=
  let k := z.1.2.2 i
  z.2.1 i j + (z.2.2.1 k j + z.2.2.2.1 k j + z.2.2.2.2.1 k j + z.2.2.2.2.2.1 k j) +
    z.2.2.2.2.2.2 k j

theorem merge_eq (x : Input F) (m : ℕ) :
    grid (0:F) (rows x.1) (cols x.1) (merge (pieces x m)) = run x m := by
  apply grid_same
  intro i a j b
  simp only [merge,pieces,pile,grid,tab_in _ _ a,tab_in _ _ b,cell,priceSum]
  norm_num [sum_range_succ]

variable {x : ι → Input F} {n c p m : ι → ℕ}
    (d : 0 < δ) (u : ∀ i, Valid (x i) (n i) (c i) (p i))
include d u

theorem paid_pieces :
    Paid F (fun i => (x i,m i)) (fun i => pieces (x i) (m i))
      (fun i => amount δ (x i) (n i) (c i) (p i) (m i)) := by
  let T := fun i => amount δ (x i) (n i) (c i) (p i) (m i)
  let a := fun i => (x i,m i)
  have t : Budget T := fun i => (u i).floor.trans (u i).more
  have b := Paid.input (F:=F) (a:=a) (T:=T)

  have q (k : ℕ) (h : k ≠ 0) : Paid F a (fun i => result (priced (x i) k)) T :=
    (b.thenFixed (Fixed.var.fst.pair (Fixed.num k)) t).seq
      ((paid_price d u (k:=fun _ => k) (fun _ => h)).mono (fun i => (u i).more))
  exact b.fst.pair ((paid_pile d u).pair ((q 2 (by decide)).pair
    ((q 3 (by decide)).pair ((q 4 (by decide)).pair ((q 5 (by decide)).pair
      (q 1 (by decide)))))))

theorem paid_run :
    Paid F (fun i => (x i,m i)) (fun i => run (x i) (m i))
      (fun i => amount δ (x i) (n i) (c i) (p i) (m i)) := by
  let T := fun i => amount δ (x i) (n i) (c i) (p i) (m i)
  have t : Budget T := fun i => (u i).floor.trans (u i).more
  have h := Fixed.grid (show Fixed F (fun y : Parts F => rows y.1.1) by circuit)
    (show Fixed F (fun y : Parts F => cols y.1.1) by circuit)
    (Fixed.lit 0) (show Fixed F (fun z : (Parts F × ℕ) × ℕ => merge z.1.1 z.1.2 z.2)
      by circuit) (fun i => pieces (x i) (m i)) t
    (fun i => by
      obtain ⟨a,b,c⟩ := (u i).dimensions d
      exact ⟨a.trans (u i).more,b.trans (u i).more,c.trans (u i).more⟩)
  exact ((paid_pieces d u).seq h).congr (fun _ => merge_eq _ _)

end NR15.Flag.Replay
