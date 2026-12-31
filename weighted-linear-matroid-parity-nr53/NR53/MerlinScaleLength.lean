import NR53.RedstartOutput
import NR53.KiteRate
import NR53.OrioleExitTight

/-! The row count on the full cabinet is bounded by its numerical height, including an empty row side. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}
variable {M : ℕ}
open Packing
open Ordinary NR53.Interval
variable {b : Answer} {opt : ℕ × ℕ × Bool} {f : Mem ℕ}
  {g : Fin n → Prop} {u₀ : Fin n → Fin n} {k₀ : ℕ}
  {machine : Recovery.Extract.Machine F k₀ δ}
variable [Fintype U] {e : ↥(chosen r b.2) → Fin n}
open Recovery.Extract
open Recovery.Upper
variable {W K u₁ o i₁ t₀ : ℕ} {z₁ : Engine F k₀ δ}
  {a₀ : Launch F} {Y : Packing.Command F}

theorem rows_height (x : Cabinet F) (n : ℕ) :
    rowCount (columns n x) ≤ (litData x.1.1).1.2 := by
  let L := Bands.rows (columns n x) Set.univ
  have e : L.image Fin.val ⊆ range (litData x.1.1).1.2 := by
    intro i y
    obtain ⟨i,t,rfl⟩ := mem_image.mp y
    have k := (in_rows.mp t).2
    exact mem_range.mpr (small_mem.mp (of_decide_eq_true k))
  have h := card_le_card e
  rw [card_image_of_injective _ Fin.val_injective,card_range] at h
  exact h

structure Limits (δ : ℝ) (K u n W N D H r : ℕ) : Prop where
  two : 2 ≤ K
  large : 13*n ≤ N
  fits : W ≤ N
  rows : r ≤ N
  depth : D+1 ≤ K*u^2
  threshold : H ≤ K*u^8
  fee : 2*constantFor δ ≤ K

theorem Limits.factor (e : Limits δ K u₁ n W N D H r) :
    N ≤ K*N := Nat.le_mul_of_pos_left _ (by have := e.two;omega)

theorem Limits.pair (e : Limits δ K u₁ n W N D H r) {t : ℕ} (w : t ≤ W) :
    r+t ≤ K*N := by
  have y := Nat.mul_le_mul_right N e.two
  have := e.rows
  have := e.fits
  omega

/-! Apply the same limits to the packed command that results from the directory construction. -/
theorem Limits.bounds (a : Limits δ K opt.1 n W N D H r)
    (q : Entrance R x g u₀ r b e f opt) :
    Recovery.Upper.Bounds δ opt.1 N K (rowCount (columns n x)) W (D+1) (smallFee δ H W) := by
  refine ⟨(rows_height x n).trans (?_ : (litData x.1.1).1.2 ≤ K*opt.1^12),
    a.fits.trans a.factor,a.depth,H,a.threshold,?_⟩
  · have := q.cap
    exact (by omega : (litData x.1.1).1.2 ≤ opt.1^12).trans
      (Nat.le_mul_of_pos_left _ (by have := a.two; omega))
  · exact mul_le_mul_of_nonneg_right a.fee (limitRate_nn ..)

theorem Present.scale (v : c.Present x R (columns n x) D m W)
    (a : Limits δ K opt.1 n W N D H r) (q : Entrance R x g u₀ r b e f opt) :
    Scale δ (smallFee δ H W) (rowCount (columns n x)) W D (13*n) N K
      (order (start c x D r b f opt)) := by
  rw [start_order v]
  refine ⟨a.pair v.tags_fit,?_,a.large,a.bounds q⟩
  change (litData x.1.1).1.1+r ≤ K*N
  rw [q.display.view.length,add_comm]
  exact a.pair (by have := v.width;omega)

/-! Estimate the setup cost using the depth limit, the full axis bound and the actual row cap. Both passes are charged. -/
theorem filled (p : 0 < u₁) (e : 0 < δ) (t : n+2 ≤ N) (d : D+1 ≤ K*u₁^2)
    (a : t₀ ≤ u₁^12) :
    cost D n t₀ + ((n:ℝ)+1)*(t₀+1:ℝ) ≤
      (4*(K:ℝ))*(u₁:ℝ)^14*Interval.rate δ u₁ N := by
  have z : (t₀:ℝ)+1 ≤ 2*(u₁:ℝ)^12 := by
    have : t₀+1 ≤ 2*u₁^12 := by have := pow_pos p 12; omega
    exact_mod_cast this
  have l : (n:ℝ)+2 ≤ Interval.rate δ u₁ N :=
    le_trans (b:=(N:ℝ)) (by exact_mod_cast t)
      (Ordinary.Route.multiplier_ge (pow_pos p 12) e.le N)
  have f : (D:ℝ)+1 ≤ K*(u₁:ℝ)^2 := by exact_mod_cast d
  have v : ((n:ℝ)+1)*(t₀+1:ℝ) ≤ cost D n t₀ := by
    unfold cost
    exact (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+1 ≤ n+2) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  have s : cost D n t₀ ≤ K*(u₁:ℝ)^2*(Interval.rate δ u₁ N*(2*(u₁:ℝ)^12)) := by
    unfold cost
    exact mul_le_mul f (mul_le_mul l z (by positivity) ((by positivity : (0:ℝ) ≤ n+2).trans l))
      (by positivity) (by positivity)
  exact (add_le_add s (v.trans s)).trans_eq (by ring)

theorem cost_mono (h : i₁ ≤ t₀) : cost D n i₁ ≤ cost D n t₀ := by
  unfold cost
  gcongr

/-! Amortize the preprocessing of a displayed cabinet using the very charge that accounts for the ensuing search. -/
theorem Present.setup (v : c.Present x R (columns n x) D m W) (y : Stacked R x pieces)
    (a : Limits δ K opt.1 n W N D H r) (q : Entrance (startHubs R x.1.1) x g u₀ r b e f opt)
    (p : 0 < opt.1) (de : 0 < δ) (d : 14 ≤ o) :
    let l := start c x D r b f opt
    prelim l ≤ (4*(K:ℝ))*((Packing.work k₀ o (order l):ℝ)*Interval.rate δ opt.1 N) := by
  let l := start c x D r b f opt
  apply work_lift (order l) k₀ (by positivity)
  apply raise_scales p de N _ (by positivity) d
  rw [(v.loaded y).2]
  apply (add_le_add (cost_mono (rows_height x n)) le_rfl).trans
  have t : x.1.1.1.1.1.1 = n := q.display.view.length
  unfold aspect
  rw [t]
  exact filled p de (by have := a.fits;have := v.width;omega) a.depth
    (show (litData x.1.1).1.2 ≤ opt.1^12 by have := q.cap;omega)

/-! Include preparation, search, mask reads, and the application to the outer labels in one actual running time bound. -/
def Engine.coeff (z : Engine F k₀ δ) (K : ℕ) :=
  (z.factor:ℝ)*(4*(K:ℝ))+runCoeff z.machine K

theorem Engine.coeff_nn (z : Engine F k₀ δ) (K : ℕ) (h : 0 < δ) :
    0 ≤ z.coeff K := add_nonneg (by positivity) (runCoeff_nn h ..)

def Counts (m n K i : ℕ) (a : Launch F) (y : Extract.Readout F) :=
  3*(dispatch (order a)).1.length y.1.1 ≤ K*(dispatch (order a)).2.1^i ∧
    usedLabels (m+n) y.1 ≤ K*(dispatch (order a)).2.1^i

theorem Engine.total (v : c.Present x R (columns n x) D m W) (y : Stacked R x pieces)
    (a : Limits δ K opt.1 n W N D H r) (q : Entrance (startHubs R x.1.1) x g u₀ r b e f opt)
    (p : 0 < opt.1) (de : 0 < δ) (g₁ : i₁ ≤ 12) (l : (i₁:ℝ)*(5/4) = t₀)
    (u : t₀ ≤ o) (d : 14 ≤ o)
    (j : z₁.paid (smallFee δ H W) (rowCount (columns n x)) W D (13*n)
      (start c x D r b f opt))
    (b₀ : Counts m n K i₁ (start c x D r b f opt) (z₁.code.run (start c x D r b f opt)).1) :
    let y := start c x D r b f opt
    ((z₁.code.run y).2:ℝ) ≤ z₁.coeff K*((Packing.work k₀ o (order y):ℝ)*Interval.rate δ opt.1 N) := by
  have t := v.setup (k₀:=k₀) y a q p de d
  have s : 0 < N := by have := a.fits;have := v.width;omega
  obtain ⟨j₀,h,r₀⟩ := j
  have l₀ : (order (start c x D r b f opt)).2.1.1.2 = m+n := by rw [start_order v];rfl
  have z := h.price (a:=order (start c x D r b f opt)) (i:=i₁) de s p (v.lit.scale a q) b₀.1 (by rw [l₀];exact b₀.2) g₁ l u d
  refine r₀.trans ((add_le_add (mul_le_mul_of_nonneg_left t (by positivity)) z).trans_eq ?_)
  simp only [Engine.coeff,add_mul,mul_assoc,order,start,dispatch,orders]

/-! Both the input and returned ordinary sets fit a basis of the same rank. This is the unconditional length bound for the exceptional case. -/
section
open Rack
variable {task : NR53.Interval.Request F} {z₂ : Extract.Readout F}

theorem basis_length {h : Loom F} {l : ℕ} {y : Answer} (q : h.From l y) :
    h.length y ≤ h.r := by
  have u : 2*(h.set y).card+(h.left y).card = h.r := q.valid.2
  have t : 2*(givenPairs h.p h.k).card+(loose h.r h.k).card = h.r := h.sized.tall
  have z₀ : (givenPairs h.p h.k \ h.set y).card ≤ (givenPairs h.p h.k).card := card_le_card sdiff_subset
  have z₁ : (h.set y \ givenPairs h.p h.k).card ≤ (h.set y).card := card_le_card sdiff_subset
  unfold Loom.length distance
  omega

theorem Counts.broad (h : Allowed (dispatch (order a₀)) C₀)
    (q : (dispatch (order a₀)).1.From (stopAt k₀ (dispatch (order a₀))) z₂.1.1)
    (l : 6 ≤ K)
    (v : usedLabels (m+n) z₂.1 ≤ 6*(dispatch (order a₀)).2.1^12) :
    Counts m n K 12 a₀ z₂ :=
  ⟨Nat.mul_le_mul (by omega) ((basis_length q).trans h.rows),
    v.trans (Nat.mul_le_mul_right _ l)⟩

theorem Counts.tiny (h : (dispatch (order a₀)).1.length z₂.1.1 ≤ k₀*(dispatch (order a₀)).2.1^8)
    (l : 3*k₀ ≤ K)
    (v : usedLabels (m+n) z₂.1 ≤ K*(dispatch (order a₀)).2.1^8) :
    Counts m n K 8 a₀ z₂ := by
  refine ⟨(Nat.mul_le_mul_left 3 h).trans ?_,v⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ l

end

end NR53.Branched.Rescan.Period.Stock
