import NR53.WideLabHiddenPayProject
import NR53.TieLabObserveDepth
import NR53.PeelTraverse

/-! Discarding exposed stack prefixes never increases either potential used to charge the rapid reader. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader
open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}
open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}
open Replace.Passage
variable {N U : ℕ} {w : ι → Flip.Board F} {n₀ r₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {a₀ : ι → Tables}

theorem spent (x : Cabinet F) (i : Fin n) (d : ℕ) (h : d ≤ Level.depth x i.val) :
    Pile.leads (past x d i) i.val (label x i.val d) ≤ Collect.scoreAt (Roll.layer x) i ∧
    Pile.tokens (past x d i) i.val (label x i.val d) ≤ Collect.fundsAt (Roll.layer x) i := by
  induction d with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ d ih =>
    have k : 0 < (past x d i).2.1 := by rw [past_depth];omega
    obtain ⟨l,m⟩ := ih (Nat.le_of_succ_le h)
    rw [← next_label x i,past_lower]
    exact ⟨(Pile.leads_down _ _ _).trans l,(Pile.tokens_pop k _ _).1.trans m⟩

theorem scores (q : Verified x C root s) (z : r ≤ n)
    (b : x.1.1.1.1.1 = (n,r)) (D H : ℕ) (i : Fin n) :
    let a := tables n r D H x
    let v := Roll.layer (keep a x)
    let u := Roll.layer x
    (v.2.2 i.val).2.1 ≤ (u.2.2 i.val).2.1 ∧
    Collect.scoreAt v i ≤ Collect.scoreAt u i ∧
    Collect.fundsAt v i ≤ Collect.fundsAt u i := by
  intro a v u
  have g : v.2.2 i.val = core n a x i := saved a b i
  by_cases m : i ∈ area n a
  · obtain ⟨j,d,c,w⟩ := (in_virtual q z).mp m
    have y : v.1.2.1 i.val = label x i.val d := by
      simp only [v,Roll.layer,keep,b,tab_in _ _ i.isLt]
      exact (same q z c w).2.1.trans w.2.symm
    have p := spent x i d w.1
    have h : v.2.2 i.val = past x d i := g.trans (same q z c w).2.2.2
    rw [Collect.scoreAt,Collect.fundsAt,h,y,past_depth]
    exact ⟨Nat.sub_le _ _,p⟩
  have f : (v.2.2 i.val).2.1 = 0 := by rw [g];exact none m
  rw [Collect.score_zero i f,Collect.funds_zero i f,f]
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem measures (q : Verified x C root s) (z : r ≤ n)
    (b : x.1.1.1.1.1 = (n,r)) (D H : ℕ) :
    let v := Roll.layer (keep (tables n r D H x) x)
    let u := Roll.layer x
    Roll.depth v ≤ Roll.depth u ∧ Collect.Rapid.units n v ≤ Collect.Rapid.units n u := by
  intro v u
  have a := scores q z b D H
  have l : Roll.depth v ≤ Roll.depth u := by
    rw [Roll.depth,Roll.depth,show v.1.1.1 = n from congrArg Prod.fst b,
      show u.1.1.1 = n from congrArg Prod.fst b,totalN,totalN]
    exact sum_le_sum fun i _ => (a i).1
  exact ⟨l,min_le_min (sum_le_sum fun i _ => (a i).2.1)
    (Nat.mul_le_mul (sum_le_sum fun i _ => (a i).2.2) (logFactor_mono l))⟩

/-! Count the actual events, shortened archive length, and the rank side of each multiplication. -/
section
open Phys.Reader.Collect Collect.Splitter

theorem packed_le (w : Observed.Source n r y) :
    packedCount n y ≤ Rapid.units n (Roll.layer y) := by
  have e := w.rapid.cost (Roll.depth (Roll.layer y)+1) (Collect.start (Roll.layer y))
  rw [packedCount,show Actual.record (Uncut.thin y) = Collect.extract (Roll.layer y) from
    strip_extract (Roll.layer y),← w.rapid.same]
  exact (Reduce.count _ _).trans (e.1.trans_eq (zero_add _))

theorem stack_le (n : ℕ) (y : Cabinet F) :
    (Observed.stack n y).1.1 ≤ packedCount n y :=
  Reduce.Peel.size_walk _ _ _ _ _

theorem clocked (w : Observed.Source n r y) (z : r ≤ n) :
    eventCount (Roll.layer y) ≤ n*(2*r+2) + 2*Rapid.units n (Roll.layer y) := by
  have a : Organized (Bands.colors n (Retie.lit n r)) (Collect.extract (Roll.layer y)) := by
    rw [Retie.lit_bits]
    exact w.organized
  have b := Traffic.total_events (lit:=Retie.lit n r) w.rapid a
  rw [Observed.row_count z] at b
  rw [eventCount,w.rapid.size]
  have e := w.rapid.cost (Roll.depth (Roll.layer y)+1) (Collect.start (Roll.layer y))
  exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (e.1.trans_eq (zero_add _))) _)

theorem rows_le (t : Flip.Encodes board C (rowBits n r)) : Reduce.Peel.height board ≤ r := by
  have v : Lists board.2.1 n (enumerate board.2.1 board.1) := by
    rw [t.size]; exact enumerate_spec _ _
  have valid (i : Fin (Reduce.Peel.height board)) : (enumerate board.2.1 board.1).2 i.val < r := by
    obtain ⟨b,e⟩ := v.valid _ i.isLt
    exact of_decide_eq_true ((t.color ⟨_,b⟩).symm.trans e)
  let f := fun i : Fin (Reduce.Peel.height board) => (⟨_,valid i⟩ : Fin r)
  have g : Function.Injective f := fun i j e =>
    Fin.ext (v.inject _ i.isLt _ j.isLt (congrArg Fin.val e))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f g

theorem images_le (h : Callable n r y R) (z : r ≤ n) :
    (images n r R).1 ≤ 4*r+2 := by
  have b := h.portrait.bound
  change (images n r R).1 ≤ 4*(Bands.rowSet n (Retie.lit n r)).card+2 at b
  rwa [Observed.row_count z] at b

end

/-! A common tariff for the reader, the shortened postorder and both rectangular products. -/
section
variable {m ℓ₀ c d₀ : ℕ}

def productRate (δ : ℝ) (m N : ℕ) :=
  WideChoice.tariff (9/4+δ) (16*m) (216*N)

def portRate (δ : ℝ) (m N : ℕ) : ℝ :=
  ((N*m*logFactor (200*N)^2:ℕ):ℝ) + productRate δ m N * logFactor (200*N)

def reserve (δ : ℝ) (m N : ℕ) : ℝ := 1000000 * portRate δ m N

theorem baseline (δ : ℝ) (m N : ℕ) :
    ((N*m*logFactor (200*N)^2:ℕ):ℝ) ≤ portRate δ m N :=
  le_add_of_nonneg_right (mul_nonneg (WideChoice.nonneg ..) (Nat.cast_nonneg _))

theorem labor_floor (δ : ℝ) (m N : ℕ) :
    productRate δ m N ≤ portRate δ m N :=
  (le_mul_of_one_le_right (WideChoice.nonneg ..) (Nat.one_le_cast.mpr (logFactor_pos (200*N)))).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem labor_fit (δ : ℝ) (m N : ℕ) :
    productRate δ m N ≤ reserve δ m N :=
  (labor_floor δ m N).trans (le_mul_of_one_le_left
    ((Nat.cast_nonneg _).trans (baseline ..)) (by norm_num))

theorem reader_bound (a : n ≤ 200*N) (b : r ≤ m)
    (g : 1 ≤ m) (h : 1 ≤ N) (k : 1 ≤ ℓ₀) :
    (n+12*(n*(2*r+2)+2*(152*N*ℓ₀))+4)*(ℓ₀+8*ℓ₀) ≤ 1000000*(N*m*ℓ₀^2) := by
  have w : n*(2*r+2) ≤ 800*(N*m*ℓ₀) := by
    refine (Nat.mul_le_mul a (by omega : 2*r+2 ≤ 4*m)).trans ?_
    exact (show 200*N*(4*m) = 800*(N*m) by ring).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ k))
  have e : N*ℓ₀ ≤ N*m*ℓ₀ :=
    Nat.mul_le_mul_right ℓ₀ (Nat.le_mul_of_pos_right N g)
  have f : N ≤ N*m*ℓ₀ := (Nat.le_mul_of_pos_right N k).trans e
  have r : n+12*(n*(2*r+2)+2*(152*N*ℓ₀))+4 ≤ 14000*(N*m*ℓ₀) := by
    rw [Nat.mul_assoc 152]
    omega
  exact (Nat.mul_le_mul_right _ r).trans
    ((show 14000*(N*m*ℓ₀)*(ℓ₀+8*ℓ₀) = 126000*(N*m*ℓ₀^2) by ring).trans_le
      (Nat.mul_le_mul_right _ (by decide)))

theorem pack_log (g : c ≤ 152*N*logFactor N) :
    logFactor c ≤ 8*logFactor (200*N) := by
  have z : logFactor N ≤ N+2 := Nat.log_le_self _ _
  apply Observed.log_bound
  have t := g.trans (Nat.mul_le_mul_left (152*N) z)
  nlinarith [Nat.zero_le (N^4),Nat.zero_le (N^3),Nat.zero_le (N^2)]

/-! Bound the postorder charge, including the actual length of the label directory and the lookup depth. -/
section

theorem office_bound (a : n ≤ 200*N) (b : r ≤ m)
    (g : 1 ≤ m) (h : 1 ≤ N) (k : 1 ≤ ℓ₀)
    (w : c ≤ 152*N*ℓ₀) (z : logFactor c ≤ 8*ℓ₀) (t : logFactor d₀ ≤ 8*ℓ₀) :
    20*(r+1)*(c+(n+1)*(logFactor c+logFactor d₀+1)) ≤ 1000000*(N*m*ℓ₀^2) := by
  have p : c+(n+1)*(logFactor c+logFactor d₀+1) ≤ 4000*N*ℓ₀ := by
    refine (Nat.add_le_add w (Nat.mul_le_mul (by omega : n+1 ≤ 201*N)
      (by omega : logFactor c+logFactor d₀+1 ≤ 17*ℓ₀))).trans ?_
    exact (show 152*N*ℓ₀+201*N*(17*ℓ₀) = 3569*N*ℓ₀ by ring).trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  refine (Nat.mul_le_mul (by omega : 20*(r+1) ≤ 40*m) p).trans ?_
  rw [show 40*m*(4000*N*ℓ₀) = 160000*(N*m*ℓ₀) by ring]
  exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ (by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ k))

open Postorder.Split Pages.Compressed

theorem charge_bound (e : 0 < δ) (a : n ≤ 200*N) (b : r ≤ m)
    (g : 1 ≤ m) (h : m ≤ N) :
    2 * charge δ n (4*r+2) 0 ≤ 1000000*(productRate δ m N * logFactor (200*N)) := by
  have c := logFactor_mono a
  have p := logFactor_pos (200*N)
  have v : (logFactor n:ℝ)+1 ≤ 2*(logFactor (200*N):ℝ) := by
    exact_mod_cast (by omega : logFactor n+1 ≤ 2*logFactor (200*N))
  have k : charge δ n (4*r+2) 0 ≤ productRate δ m N * (2*logFactor (200*N)) :=
    mul_le_mul (WideChoice.increase (by linarith)
      (by omega : 0+2*(4*r+2+0)+1 ≤ 16*m) (by omega : n+2*(4*r+2+0)+1 ≤ 216*N))
      v (by positivity) (WideChoice.nonneg ..)
  have r₀ : 0 ≤ productRate δ m N * logFactor (200*N) :=
    mul_nonneg (WideChoice.nonneg ..) (Nat.cast_nonneg _)
  linarith

theorem archive_bound (e : 0 < δ) (a : n ≤ 200*N) (b : r ≤ m)
    (g : 1 ≤ m) (h : m ≤ N) (w : c ≤ 152*N*logFactor N)
    (t : logFactor d₀ ≤ 8*logFactor (200*N)) :
    sparsePrice δ n c r 0 d₀ ≤ reserve δ m N := by
  have d := charge_bound e a b g h
  have u := office_bound a b g (g.trans h) (logFactor_pos (200*N)) (w.trans
    (Nat.mul_le_mul_left (152*N) (logFactor_mono (by omega)))) (pack_log w) t
  rw [reserve,portRate,mul_add,add_comm,sparsePrice,Nat.cast_zero,add_zero]
  exact add_le_add d (by exact_mod_cast u)

end

/-! The peeled products fit a common row envelope using only the true rank and the real column width. -/
section

structure Room (n r m N : ℕ) (y : Cabinet F) (w : Flip.Board F) : Prop where
  width : n ≤ 200*N
  rows : r ≤ n
  rank : r ≤ m
  positive : 1 ≤ m
  broad : m ≤ N
  units : Collect.Rapid.units n (Roll.layer y) ≤ 152*N*logFactor N
  query : logFactor (Roll.depth (Roll.layer y)) ≤ 8*logFactor (200*N)
  start : Observed.Source n r y
  setup : Callable n r y (Observed.stack n y)
  count : w.1 = n
  active : Reduce.Peel.height w ≤ r

namespace Room

variable (g : Room n r m N y board)
include g

theorem bill (e : 0 < δ) :
    Replace.bill δ (images n r (Observed.stack n y)) ≤ reserve δ m N := by
  let j := images n r (Observed.stack n y)
  have v := (Replace.span_bound j.1)
  have b : j.1 ≤ 4*r+2 := images_le g.setup g.rows
  have w : j.2.1.1 = n := rfl
  obtain ⟨l,_,h,p,s,_⟩ := g
  refine le_trans ?_ (labor_fit δ m N)
  change WideChoice.tariff (9/4+δ) (Replace.spanSize j.1) (j.2.1.1+Replace.spanSize j.1) ≤ _
  exact WideChoice.increase (by linarith) (by omega) (by omega)

theorem work (e : 0 < δ) :
    Replace.Passage.labor δ (feed n r (Observed.stack n y) board) ≤ reserve δ m N := by
  let j := images n r (Observed.stack n y)
  let a := feed n r (Observed.stack n y) board
  have v := Replace.span_bound j.1
  have b : j.1 ≤ 4*r+2 := images_le g.setup g.rows
  have l : Replace.Passage.size a = Replace.spanSize j.1 + Reduce.Peel.height board := rfl
  have w : Replace.Passage.width a = board.1 + Replace.Passage.size a := rfl
  obtain ⟨o,_,h,p,s,_,_,_,_,u,d⟩ := g
  refine le_trans ?_ (labor_fit δ m N)
  change WideChoice.tariff (9/4+δ) (Replace.Passage.size a) (Replace.Passage.width a) ≤ _
  exact WideChoice.increase (by linarith) (by omega) (by omega)

theorem exposure (δ : ℝ) : Reduce.Peel.area board ≤ reserve δ m N := by
  have l := g.width
  have b := g.active.trans g.rank
  have t := g.count
  have p := g.positive
  have q := p.trans g.broad
  have v : (Reduce.Peel.height board+1)*(board.1+1) ≤ 1000000*(N*m*logFactor (200*N)^2) := by
    refine (Nat.mul_le_mul (by omega : Reduce.Peel.height board+1 ≤ 2*m)
      (by omega : board.1+1 ≤ 201*N)).trans ?_
    rw [show 2*m*(201*N) = 402*(N*m) by ring]
    exact Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (baseline δ m N) (by norm_num : (0:ℝ) ≤ 1000000))
  unfold Reduce.Peel.area Reduce.line
  exact_mod_cast v

end Room

end

/-! Every term in the D.1 program is paid by a single bound, including the binary searches and panel writes. -/
section
open Phys.Reader.Collect Collect.Splitter
open Postorder.Split Pages.Compressed
namespace Room
variable (g : Room n r m N y board)

include g

theorem reader (δ : ℝ) : readerFee (Roll.layer y) ≤ reserve δ m N := by
  have e := (clocked g.start g.rows).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (g.units.trans (Nat.mul_le_mul_left (152*N) (logFactor_mono (show N ≤ 200*N by omega))))) _)
  have c := logFactor_mono g.width
  have l := g.query
  have w := reader_bound g.width g.rank g.positive (g.positive.trans g.broad)
    (logFactor_pos (200*N))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (baseline δ m N) (by norm_num : (0:ℝ) ≤ 1000000))
  rw [show (1000000:ℝ) = ((1000000:ℕ):ℝ) from by norm_num,← Nat.cast_mul,readerFee]
  refine Nat.cast_le.mpr (le_trans ?_ w)
  simp only [Splitter.rate,firstView,g.start.rapid.size]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem packed (δ : ℝ) : (packedCount n y:ℝ) ≤ reserve δ m N := by
  have h := (packed_le g.start).trans (g.units.trans
    (Nat.mul_le_mul_left _ (logFactor_mono (show N ≤ 200*N by omega))))
  have w : packedCount n y ≤ 1000000*(N*m*logFactor (200*N)^2) := by
    refine h.trans ?_
    rw [Nat.mul_assoc,sq]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ g.positive) (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (baseline δ m N) (by norm_num : (0:ℝ) ≤ 1000000))
  exact_mod_cast w

theorem funding (e : 0 < δ) : Fuel δ n r y board (reserve δ m N) := by
  have x : (n:ℝ) ≤ reserve δ m N := by
    rw [← g.count]
    exact (Reduce.Peel.area_ok board).2.2.1.trans (g.exposure δ)
  refine ⟨x,g.reader δ,g.packed δ,?_,g.bill e,g.exposure δ,g.work e⟩
  let R := Observed.stack n y
  change sparsePrice δ n R.1.1 (Bands.rowSet n (Retie.lit n r)).card 0
    (Roll.depth (Roll.layer y)) ≤ _
  rw [Observed.row_count g.rows]
  exact archive_bound e g.width g.rank g.positive g.broad
    ((stack_le n y).trans ((packed_le g.start).trans g.units)) g.query

end Room
end

end

end Hidden

end NR53.Branched.Rescan.Period
