import GMP.Near.Short.Universal

/-!
# End-to-end small scalar predecessor directories
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed GMP.Near.Micro

abbrev Job := Sizes × Input

def common : Job → Run Kit :=
  Fixed.both (fun z => tables z.1) (fun z => setup z.2)

def buildIndex (k : ℕ) := Fixed.stage common (fun z => roster k z.2)

theorem checkedCommon : Checked Bit (fun z => keep z (common z)) :=
  checkedBoth (checkedLeft checkedTables) (checkedRight checkedSetup)

theorem checkedIndex (k : ℕ) : Checked Bit (fun z => keep z (buildIndex k z)) :=
  Fixed.checkedStage checkedCommon (checkedRight (checkedRoster k))

structure Indexed (s k A : ℕ) (y : Bins.Feed) (z : Bins.Depot) (w : Search) : Prop where
  tables : Pred.Valid s A w.1.1
  chart : Charted y z w.1.2 A
  prepared : Ready s k A w.1.2 w.2

def costSize (s A d : ℕ) (z : Bins.Depot) :=
  universal s A d + Bins.owners (Bins.file z) + Bins.length z+1

theorem buildIndex_spec (k : ℕ) : ∃ C d, ∀ s A y z, Bins.Stock z →
    Bins.Records y (Bins.file z) → (∃ h, Layout y.1.1 y.1.2.size h A) →
    y.2.1 ≤ 2^(s*k) →
    let out := buildIndex k ((s,A),y.1.1,z)
    Indexed s k A y z out.1 ∧ out.2 ≤ C*costSize s A d z := by
  obtain ⟨P,D,ts⟩ := tables_spec
  obtain ⟨B,ls⟩ := setup_spec
  obtain ⟨R,rs⟩ := roster_spec k
  refine ⟨P+B+R+3,D,?_⟩
  intro s A y z ok records layout fit
  obtain ⟨data,budget⟩ := ts s A
  obtain ⟨lib,work⟩ := ls (y.1.1,z)
  have chart : Charted y z (setup (y.1.1,z)).1 A := ⟨layout,ok,records,lib⟩
  obtain ⟨ready,price⟩ := rs _ _ _ _ _ _ chart data fit
  refine ⟨⟨data,chart,ready⟩,?_⟩
  rw [chart.size,chart.len] at price
  let M := costSize s A D z
  have bound : Bins.owners (Bins.file z)+Bins.length z+1 ≤ M := by unfold M costSize; omega
  have h := work.trans (Nat.mul_le_mul_left B bound)
  have g := price.trans (Nat.mul_le_mul_left R bound)
  have t := budget.trans (Nat.mul_le_mul_left P
    (show universal s A D ≤ M by unfold M costSize; omega))
  simp only [buildIndex,Fixed.stage,common,Fixed.both,Cost.bind,ret,keep,Nat.add_mul]
  unfold M at h g t bound
  omega

theorem Indexed.seek {s k A u t : ℕ} {y : Bins.Feed} {z : Bins.Depot} {w : Search}
    (h : Indexed s k A y z w) (hu : u < Bins.owners (Bins.file z)) (ht : t < 4) (d : ℕ) :
    Boundary (extent w.1.2 u) (key w.1.2 u t) d (answer k (w,u,t,d)) :=
  h.prepared.seek h.tables (hu.trans_eq h.chart.size.symm) ht d

end GMP.Near.Short
