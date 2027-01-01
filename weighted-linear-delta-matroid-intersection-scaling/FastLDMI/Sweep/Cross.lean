import FastLDMI.Sweep.Coefficients

/-!
# Moving all reads in one later interval

Only entries with update time earlier than the query are supplied to
this call. Consequently all dense and all interval terms are ordinary
rectangular products, with two orientations in each case.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

def sparse (d : Bank) (H : ℕ) (S : Scheme K k n)
    (Y : Rect K k n) (q : Fin p → Fin n) : Result (Rect K p n × Rect K n p) :=
  let a := small S
  let b := requested Y q
  let t := longer Y id
  let x := restricted d (side_pos H k) S.zone b.value a.value
  let y := queries d H S.zone t.value a.value q
  ⟨(Matrix.of x.value,Matrix.of y.value),
    1+1+1+a.cost+1+b.cost+1+t.cost+1+x.cost+1+y.cost+2⟩

def sparseCost (d : Bank) (H : ℕ) (S : Scheme K k n) (q : Fin p → Fin n) :=
  3 + rowCost k n 10 + 1 + rowCost p k 7 + 1 + rowCost n k 7 + 1 +
    restrictedCost d K (side H k) p S.zone + 1 + queriesCost d K H S.zone q + 2

theorem sparse_eq (g : d.Good) {S : Scheme K k n} (a : S.Good H)
    (Y : Rect K k n) (q : Fin p → Fin n) :
    sparse d H S Y q =
      ⟨((pickCols Y q)ᵀ * S.narrow,pickCols (Yᵀ * S.narrow) q),sparseCost d H S q⟩ := by
  have t := queries_eq g H ((draw Y id)ᵀ) S.narrow q a.support
  simp only [sparse,small_eq,requested_eq,longer_eq,restricted_eq g _ _ _ a.support,t]
  rfl

def cross (d : Bank) (H : ℕ) (S : Scheme K k n)
    (Y : Rect K k n) (q : Fin p → Fin n) : Result (Rect K p n) :=
  let f := compact S.broad
  let w := sparse d H S Y q
  let x := dense d S.rho Y f.value.index q
  let y := dense d Y S.rho f.value.index q
  let r := mix w.value.1 w.value.2 x.value y.value
  ⟨r.value,1+f.cost+1+w.cost+1+x.cost+1+y.cost+1+1+r.cost⟩

def crossCost (d : Bank) (H : ℕ) (S : Scheme K k n) (q : Fin p → Fin n) :=
  1 + (compact S.broad).cost + 1 + sparseCost d H S q + 1 +
    denseCost d K n S.exceptions p + 1 + denseCost d K n S.exceptions p + 1 + 1 +
    rowCost p n 23

theorem cross_eq (g : d.Good) {S : Scheme K k n} (a : S.Good H)
    (Y : Rect K k n) (q : Fin p → Fin n) :
    cross d H S Y q = ⟨crossed S Y q,crossCost d H S q⟩ := by
  simp only [cross,sparse_eq g a,dense_eq g,mix_eq,combined Y q (compact_chosen S.broad)]
  congr 1
  simp only [crossCost,Scheme.exceptions,(compact_chosen S.broad).card]

end
end FastLDMI.Sweep
