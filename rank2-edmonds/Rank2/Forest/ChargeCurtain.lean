import Rank2.Forest.ChargeFeed

/-! Refreshing supplemental rows and individual cached entries.
In a single-gap pass the product of the block length by the
ambient dimension is itself covered by one unit. In the medium
case the supplemental cache is absent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


variable {K : Type} [Field K] {s : Lane m p} {Q : Scene m p}
    {o : Visit s.Y} {e : Departure s} {g : Gauge K} {x y : Fin m → K}
    {C : Mid m K} {R : EntryTable m p K} {a q : Probe p K}

def canvas (M n v w : ℕ) :=
  2*M*n + (Renovate.fee M n (2*(v+2*v)) +
    (ColumnSheet.price M n + (ColumnSheet.price M n + (4*Canvas.total M n +
      (Canvas.total M n*(Canvas.cellCost v+2) +
        Canvas.newCells M M v (2*(3*(2*(v+2*v)))+v)*w)))))

def curtainCoeff (f : Rates) := 70+10000000*access f

theorem canvas_cost {A M : ℕ} (hM : 0 < M) (ha : 0 < A) (n v : ℕ) :
    canvas M n v (A*n) ≤ 10000000*A*(width v*(M*n)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  unfold canvas Renovate.fee ColumnSheet.price Canvas.total Canvas.cellCost Canvas.newCells width
  simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

theorem curtain_basic (f : Rates) (j : Design m n p) (v : ℕ) :
    Curtain.expense j.single m j.block v v (f.charge j) v v ≤
      fee f m (curtainCoeff f) ((j.gap+v)*j.rate) := by
  cases hs : j.single with
  | false =>
    simp only [Curtain.expense,Bool.false_eq_true,ite_false]
    have h₀ : 2 ≤ curtainCoeff f := by unfold curtainCoeff; omega
    apply lower
    exact h₀.trans (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (Nat.add_pos_left j.terms.pos _) (positive j)))
  | true =>
    have hn := outer j
    have hm := width_le m
    have hw := charge_le f j
    have ha := j.terms.scan
    rw [j.terms.one hs,one_mul] at ha
    rw [j.terms.one hs]
    simp only [Curtain.expense,ite_true,curtainCoeff]
    apply plus
    · apply elevate
      rw [mul_right_comm 70]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (levels_le f m))
        (hm.trans ((base j).trans (Nat.le_mul_of_pos_left _ (Nat.add_pos_left Nat.one_pos _))))
    apply lower
    calc
      _ ≤ canvas (width m) j.block v (access f*j.block) := by
        have hW := width_mono hm
        simp only [ColumnSheet.price,Canvas.updatedCost,Canvas.patchW,Canvas.bill,canvas,
          Canvas.newCells,Canvas.total,Renovate.fee]
        gcongr
      _ ≤ _ := (canvas_cost (width_pos _) (access_pos f) _ _).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))

theorem curtain (f : Rates) (hh : Budget j e Q) :
    Curtain.expense j.single m j.block (e.usage Q.Y) (e.usage Q.Y) (f.charge j)
      (e.usage Q.Y) (e.usage Q.Y) ≤
      fee f m (200008*curtainCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hg := hh.gap
  have hu := hh.usage
  exact expand (curtain_basic f j _) (by omega)

def renewCoeff (f : Rates) :=
  (8*(desk f+desk f)+feedCoeff f)+(freshCoeff f+200008*curtainCoeff f)

theorem comparison_room (f : Rates) (j : Design m n p) :
    Swing.compareW f j ≤ common f j 0 + common f j 0 := by
  have hr : 18*m*levels m ≤ Road.price m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 18 (width_le m))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hl : RowDirectory.price m ≤ 2*Road.price m + 2*(47*m*levels m) := by
    unfold RowDirectory.price
    ring_nf at hr ⊢
    omega
  unfold Swing.compareW Swing.predictionW common Reserve.pollCost Reserve.frontCost
  omega

theorem compare (f : Rates) (hh : Budget j e Q) :
    Swing.compareW f j ≤ fee f m (8*(desk f+desk f)) (drop s.Y Q.Y*j.rate) :=
  (comparison_room f j).trans <|
    expand (plus (elevate (common_le f j (Nat.zero_le _)))
      (elevate (common_le f j (Nat.zero_le _)))) hh.gap

theorem renew (he : f.η ≤ 1) (hh : Budget j e Q) :
    Swing.compareW f j + f.feedW j (e.usage Q.Y) +
      (f.upW j e.size (3*e.usage Q.Y) +
      Curtain.expense j.single m j.block (e.usage Q.Y) (e.usage Q.Y)
        (f.charge j) (e.usage Q.Y) (e.usage Q.Y)) ≤
      fee f m (renewCoeff f) (drop s.Y Q.Y*j.rate) := by
  have hu := hh.usage
  have hs := hh.size
  exact plus (plus (compare f hh) (feed he hh hu))
    (plus (fresh f hh (by omega : e.size+3*e.usage Q.Y ≤ 1000000*drop s.Y Q.Y))
      (curtain f hh))

end Rank2.Forest.Epoch.Finance

