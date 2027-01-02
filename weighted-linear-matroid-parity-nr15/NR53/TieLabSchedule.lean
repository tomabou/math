import NR53.TieLabQuotes
import NR53.TileSlices

/-! Column prefix sums read from the old transfer vectors. Positive lengths enforce the strict inequality at a join even when the new row has a nonzero coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}

section

theorem invert_change (z : x s = 0) : (changeAt s x)⁻¹ = changeAt s (-x) := by
  have e : changeAt s x * changeAt s (-x) = 1 := by
    rw [change_comp s x (y:=-x) (by simp [z])];simp
  have y := (Matrix.isUnit_iff_isUnit_det _).mp (change_unit z)
  calc
    (changeAt s x)⁻¹ = (changeAt s x)⁻¹ * (changeAt s x * changeAt s (-x)) := by rw [e,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ y,Matrix.one_mul]

def Route.prior (u : Route F n Y) (o b k : ℕ) :=
  early (u.times o b) (u.columns o b) (u.now o k)

namespace Segment
variable (h : Segment u color o b s)
include h

theorem earlier (a : Fin b) (e : k ≤ b) :
    u.times o b a < u.now o k ↔ a.val < k := by
  change u.now o a.val < u.now o k ↔ _
  exact ⟨fun v => lt_of_not_ge (fun t => v.not_ge (u.now_mono _ t)),fun t => h.strict t e⟩

theorem start : u.prior o b 0 = 0 := by
  funext i
  change _ = (0:F)
  simp only [Route.prior,early]
  apply sum_eq_zero
  intro j _
  rw [ite_eq_right (mt (h.earlier j (Nat.zero_le _)).mp (Nat.not_lt_zero _))]

theorem last : u.prior o b b = summed (u.columns o b) := by
  funext i
  unfold Route.prior early summed
  apply sum_congr rfl
  intro j _
  exact ite_eq_left ((h.earlier j le_rfl).mpr j.isLt)

theorem prior_off (k : ℕ) : u.prior o b k s = 0 := by
  simp [Route.prior,early,h.no_pivot]

theorem next (e : k < b) : u.prior o b (k+1) = u.prior o b k + u.col (o+k) := by
  funext i
  have r : u.col (o+k) i = ∑ j : Fin b, if j = ⟨k,e⟩ then u.columns o b j i else 0 := by
    simp [Route.columns]
  rw [Pi.add_apply,r]
  unfold Route.prior early
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [h.earlier j (show k+1 ≤ b from e),h.earlier j e.le]
  by_cases t : j.val = k
  · rw [ite_eq_left (show j = ⟨k,e⟩ by exact Fin.ext t),
      ite_eq_left (show j.val < k+1 by omega),ite_eq_right (show ¬j.val < k by omega),zero_add]
  rw [ite_eq_right (show j ≠ ⟨k,e⟩ from fun v => t (congrArg Fin.val v)),add_zero]
  exact if_congr (by omega) rfl rfl

end Segment

end

/-! Exact multiplication of the old contact and primal maps over the whole equal-pivot interval. -/
namespace Segment
variable (h : Segment u color o b s)

section

include h

theorem raw_at (e : k ≤ b) :
    u.contact (o+k) = before s (u.times o b) (u.columns o b) (u.contact o) (u.now o k) := by
  change _ = transport (changeAt s (-u.prior o b k)) _
  induction k with
  | zero => rw [Nat.add_zero,h.start,neg_zero,change_zero,transport_one]
  | succ k ih =>
    have y := (h.rows _ e).off
    rw [h.same _ e] at y
    rw [Nat.add_succ,(h.rows _ e).table,h.same _ e,ih (by omega),transport_comp,invert_change y,
      change_comp _ _ (by simp [h.prior_off]),h.next e,neg_add_rev]

theorem raw : u.contact (o+b) = afterTable s (u.contact o) (u.columns o b) := by
  have t := h.prior_off b
  rw [h.last] at t
  rw [h.raw_at le_rfl,afterTable,invert_change t,← h.last]
  rfl

theorem map_at (e : k ≤ b) :
    u.basis (o+k) = (Matrix.toLin' (changeAt s (u.prior o b k))ᵀ).comp (u.basis o) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,h.start,change_zero]
    ext i j
    simp
  | succ k ih =>
    have y := (h.rows _ e).off
    rw [h.same _ e] at y
    rw [Nat.add_succ,(h.rows _ e).move,h.same _ e,ih (by omega),h.next e,← change_comp s _ y,
      Matrix.transpose_mul]
    ext i j
    simp only [LinearMap.comp_apply,Matrix.toLin'_apply,Matrix.mulVec_mulVec]

theorem basis : u.basis (o+b) = chainMap s (u.columns o b) (u.basis o) := by
  rw [h.map_at le_rfl,h.last];rfl

end

/-! A complete equal-pivot run satisfies the delayed-contact inequalities for a single search. The critical contact is the one immediately before the later of the two joins. -/
section

include h

theorem alongside {k : Fin b} (v : u.columns o b k i ≠ 0) :
    u.owner (o+b) i = u.owner (o+b) s := by
  have w := ((h.rows _ k.isLt).support _ v).1
  exact (h.class_iff le_rfl).mpr (.inr
    ⟨lt_of_le_of_lt ((h.in_zone k.isLt).mp w) k.isLt,h.root_first.trans_lt h.positive⟩)

theorem early_internal (t : ℤ) : Internal (u.owner (o+b))
    (changeAt s (-early (u.times o b) (u.columns o b) t)) := by
  intro i j v
  by_cases e : i = j
  · rw [e]
  rw [changeAt,Matrix.add_apply,Matrix.one_apply_ne e,zero_add,Matrix.vecMulVec_apply] at v
  by_cases y : j = s
  swap
  · exact (v (by simp [Pi.single_eq_of_ne y])).elim
  subst j
  have z := left_ne_zero_of_mul v
  rw [Pi.neg_apply,neg_ne_zero] at z
  obtain ⟨k,_,d⟩ := exists_ne_zero_of_sum_ne_zero z
  split at d
  · exact h.alongside d
  exact (d rfl).elim

set_option maxHeartbeats 500000 in
theorem pair (a : u.owner o i ≠ u.owner o j) :
    let t := max (u.delay o b i) (u.delay o b j)
    before s (u.times o b) (u.columns o b) (onChildren (u.owner (o+b)) (u.contact o)) t i j ≠ 0 →
    0 ≤ outerPrices s (u.price o) (u.delay o b) t i +
      outerPrices s (u.price o) (u.delay o b) t j := by
  let k := max (u.first o b i) (u.first o b j)
  have e : max (u.delay o b i) (u.delay o b j) = u.now o k :=
    (u.now_mono o).map_max.symm
  dsimp only
  rw [e]
  intro v
  have t := h.early_internal (u.now o k)
  have same := internal_transport t (only_children (u.owner (o+b)) (u.contact o)) i j v
  have g := ((h.class_iff le_rfl).mp same).resolve_left a
  have y : k < b := max_lt g.1 g.2
  have l : u.first o b i ≤ k := le_max_left _ _
  have r : u.first o b j ≤ k := le_max_right _ _
  have x : u.owner (o+k) i ≠ u.owner (o+k) j := by
    intro u'
    have c := ((h.class_iff y.le).mp u').resolve_left a
    exact (lt_irrefl k) (max_lt c.1 c.2)
  have orig : u.contact (o+k) i j ≠ 0 := by
    rw [h.raw_at y.le,before]
    have z : AgreesOn (u.owner (o+b)) (u.contact o)
        (onChildren (u.owner (o+b)) (u.contact o)) := only_inside (fun _ _ a => a)
    rw [(z.transport t) i j same]
    exact v
  rw [← h.after_arrival y.le l,← h.after_arrival y.le r]
  exact (h.rows k y).feasible i ((h.in_zone y).mpr l) j ((h.in_zone y).mpr r) x orig

theorem formation : Formation (u.owner o) s (u.price o) (u.delay o b) (u.times o b)
    color (u.columns o b) (onChildren (u.owner (o+b)) (u.contact o)) := by
  refine ⟨h.root_zero,fun _ => u.now_nonneg _ _,fun _ _ => h.same_time,
    h.no_pivot,fun k _ => h.eligible k,?_,onChildren_alt _ (h.rows 0 h.positive).alt,
    fun _ _ => h.pair⟩
  intro i j t
  apply (h.rows 0 h.positive).sides
  rw [onChildren_same (only_children _ _ i j t)] at t
  exact t

end

end Segment

/-! Clock time accounted to a leaf is exactly the sum of the lengths of the removed branches above it. -/
section

def Route.tall (u : Route F n Y) (k : ℕ) (i : Fin n) : ℤ :=
  ∑ m ∈ range k, if i ∈ u.zone m then (u.dur m:ℤ) else 0

theorem Route.tall_next (u : Route F n Y) (k : ℕ) (i : Fin n) :
    u.tall (k+1) i = u.tall k i + if i ∈ u.zone k then (u.dur k:ℤ) else 0 :=
  sum_range_succ _ _

def Route.limit (u : Route F n Y) (o b : ℕ) := (u.now o b).toNat

theorem Route.limit_eq (u : Route F n Y) (o b : ℕ) :
    (u.limit o b : ℤ) = u.now o b := Int.toNat_of_nonneg (u.now_nonneg _ _)

theorem Route.deadline (u : Route F n Y) (o b : ℕ) (i : Fin n) :
    u.delay o b i ≤ (u.limit o b : ℤ) := (u.delay_le _ _ _).trans_eq (u.limit_eq _ _).symm

namespace Segment
variable (h : Segment u color o b s)
include h

theorem duration_positive : 0 < u.limit o b := by
  have t := h.strict h.positive le_rfl
  rw [u.now_zero,← u.limit_eq] at t
  omega

theorem path (i : Fin n) (e : k ≤ b) :
    u.tall (o+k) i = u.tall o i + (u.now o k - u.now o (min k (u.first o b i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,u.tall_next,ih (by omega)]
    by_cases v : u.first o b i ≤ k
    · rw [ite_eq_left ((h.in_zone e).mpr v),min_eq_right v,min_eq_right (by omega),u.now_next]
      omega
    rw [ite_eq_right (mt (h.in_zone e).mp v),min_eq_left (by omega),min_eq_left (by omega)]
    omega

theorem removed (i : Fin n) :
    u.tall (o+b) i = u.tall o i + ((u.limit o b:ℤ) - u.delay o b i) := by
  rw [h.path i le_rfl,min_eq_right (u.first_bound _ _ _),u.limit_eq]
  rfl

end Segment

end

/-! A local state carries the actual interpretation of the new record at a specified position in the old run. The accumulated increase is measured separately on each physical axis. -/
section
open Wedge.Spin Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}

section

structure CheckPoint (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (initial : Fin n → ℤ) (k : ℕ) (κ : Replace.Packet F) (π p : Fin n → ℤ) : Prop where
  table : ∃ β D M, ChildrenAt τ (u.owner k) a κ β (u.contact k) D M (u.basis k) π p (u.price k) color
  used : ∀ i, |π i - initial i| + (spanAt κ i.val:ℤ) ≤ u.tall k i

namespace Segment
variable {initial : Fin n → ℤ}
variable (h : Segment u color o b s) (ck : CheckPoint τ u a color initial o κ π p)
include h ck

theorem continue_at (post : Outbook τ (u.owner (o+b)) a (afterTable s (u.contact o) (u.columns o b))
      (chainMap s (u.columns o b) (u.basis o))
      (outerPrices s (u.price o) (u.delay o b) (u.limit o b)) color z)
    (charge : Burden κ π z (fun i => (u.limit o b:ℤ)-u.delay o b i)) :
    CheckPoint τ u a color initial (o+b) (record z) (leafPrice n z) (evalAt n z.1.1.1.2) := by
  rw [u.limit_eq,← h.price,← h.raw,← h.basis] at post
  refine ⟨post,?_⟩
  intro i
  have y := charge i
  dsimp only at y
  have t := ck.used i
  have c := abs_sub_le (leafPrice n z i) (π i) (initial i)
  rw [h.removed]
  omega

end Segment

def padAxes {α : Type} (x : Fin n → α) (d : α) : Mem α :=
  fun i => if l : i < n then x ⟨i,l⟩ else d

@[simp] theorem pad_axis {α : Type} (x : Fin n → α) (d : α) (i : Fin n) :
    padAxes x d i.val = x i := by simp [padAxes,i.isLt]

end

/-! Execution relation using a single canonical local input for each interval. The postorder output, all prices and the charges come from the same terminal state. -/
section
variable {initial π' p' : Fin n → ℤ} {κ' : Replace.Packet F}

structure Journey (τ : Reprice.Task X n) (u : Route F n Y) (a : ℕ) (color : Fin n → Bool)
    (o b : ℕ) (s : Fin n) (κ : Replace.Packet F) (π p : Fin n → ℤ)
    (κ' : Replace.Packet F) (π' p' : Fin n → ℤ) : Prop where
  local_run : ∃ β D M z,
    ChildrenAt τ (u.owner o) a κ β (u.contact o) D M (u.basis o) π p (u.price o) color ∧
    Result τ (u.owner (o+b)) a s (u.price o) (u.delay o b)
      (onChildren (u.owner (o+b)) (u.contact o)) D (u.columns o b) (u.basis o) color
      κ π p (padAxes (fun i => (Recording.label τ i).val) 0) (padAxes π 0)
      (padAxes (D *ᵥ center s (u.columns o b)) 0) (u.limit o b) z ∧
    κ' = record (Uncut.thin (conclude z)) ∧
    π' = leafPrice n (Uncut.thin (conclude z)) ∧ p' = evalAt n (Uncut.thin (conclude z)).1.1.1.2

namespace Segment
variable (h : Segment u color o b s) (ck : CheckPoint τ u a color initial o κ π p)
include h ck

theorem resume (j : Journey τ u a color o b s κ π p κ' π' p') :
    CheckPoint τ u a color initial (o+b) κ' π' p' := by
  obtain ⟨_,_,_,_,_,t,rfl,rfl,rfl⟩ := j.local_run
  exact h.continue_at ck (t.next.replace (result_agrees h.confine)) t.charge

end Segment

end

end

/-! At the beginning of a local repair only the original pairs are present. Their prices can be increased independently before the first branch is processed. -/
section
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}

def bare : Spin.Structure (Fin n) → Spin.Structure (Fin n)
  | .void => .void
  | .pair j i => .pair j i
  | .merge γ η => .merge (bare γ) (bare η)
  | .stretchBy _ γ => bare γ

theorem bare_zone (β : Spin.Structure (Fin n)) : (bare β).zone = β.zone := by
  induction β with
  | void | pair => rfl
  | merge _ _ t v => rw [bare,Spin.Structure.zone,Spin.Structure.zone,t,v]
  | stretchBy _ _ t => exact t

theorem bare_nodes (β : Spin.Structure (Fin n)) : (bare β).nodes = 0 := by
  induction β with
  | void | pair => rfl
  | merge _ _ t v => rw [bare,Spin.Structure.nodes,t,v,Nat.add_zero]
  | stretchBy _ _ t => exact t

theorem bare_pairs (h : respects root β) :
    respects root (bare β) ∧ Contained root (bare β) := by
  induction β with
  | void => exact ⟨h,fun _ _ g => g.elim⟩
  | pair j i =>
    have a (l) (e : l ∈ ({j,i} : Set (Fin n))) : root j = root l := by
      rcases e with rfl|rfl
      · rfl
      exact h
    exact ⟨h,fun _ _ t => (a _ t.1).symm.trans (a _ t.2)⟩
  | merge _ _ t v =>
    exact ⟨⟨(t h.1).1,(v h.2).1⟩,fun _ _ e =>
      Or.elim e ((t h.1).2 _ _) ((v h.2).2 _ _)⟩
  | stretchBy _ _ t => exact t h

def firstTape (F : Type) [Field F] (n : ℕ) : Replace.Packet F :=
  (0,(n,fun _ => (0,(fun _ => 0),0,0,fun _ => false)),fun _ _ => 0)

theorem bare_kept (z : Built r β P p σ T A₀) (a : ℕ) (π : Fin n → ℤ) :
    ∃ Q, Kept (Branched.orderTag n (firstTape F n)).Known false 0 (bare β)
      π π (tones n a) Q (LinearEquiv.refl _ _) := by
  induction z with
  | void => exact ⟨_,.void⟩
  | pair h _ _ => exact ⟨_,.pair h (fun _ _ => rfl) (Refill.odd _ _)⟩
  | @merge γ η _ _ _ _ _ _ _ _ _ e m y =>
    obtain ⟨_,b⟩ := m
    obtain ⟨Q,g⟩ := y
    have w : Kept (Branched.orderTag n (firstTape F n)).Known false (0+(bare γ).nodes)
        (bare η) π π (tones n a) Q (LinearEquiv.refl _ _) := by
      rw [bare_nodes,Nat.add_zero]
      exact g
    exact ⟨_,.merge b w (by rw [bare_zone,bare_zone];exact e)⟩
  | raise _ _ _ _ _ _ _ _ _ m => exact m
  | adjust _ _ _ m => exact m

theorem bare_book (z : Built r β P p σ T A₀) (a : ℕ) (π : Fin n → ℤ)
    (full : β.zone = Set.univ) (pair : respects root β) :
    Footprint false (firstTape F n) (bare β) root π π (tones n a)
      (0 : Matrix (Fin n) (Fin n) F) 0 LinearMap.id := by
  obtain ⟨Q,h⟩ := bare_kept z a π
  have t : Alt (0 : Matrix (Fin n) (Fin n) F) := by intro x;simp
  refine ⟨(bare_zone β).trans full,(bare_pairs pair).1,(bare_nodes β).symm,?_,
    Q,_,matrixForm t,h,?_,?_,fun i j _ => matrix_at t i j,
      fun i j _ => matrix_at t i j,?_⟩
  · ext i j
    simp [Uncut.change]
  · apply LinearMap.ext
    intro x
    change (vac (1:Ext F (Fin n → F)))⁻¹ • firstVec (gen F x) = x
    rw [map_one,inv_one,one_smul,first_atom]
  · intro i j e;rw [matrix_at] at e;exact (e rfl).elim
  rw [forest_base]
  ext i j
  exact matrix_at t i j

/-! The zero-step case uses the literal empty packet and identity matrices. Only the user-specified changes of the original leaf charges are allowed here. -/
theorem initial (z : Built r β P p σ T A₀) (small : a ≤ n)
    (full : β.zone = Set.univ) (pair : respects (Recording.label τ) β)
    (cost : Tolls τ π) (sides : Twins (Recording.label τ) (tones n a))
    (rise : ∀ i, u.price 0 i ≤ π i)
    (group : ∀ i j, u.owner 0 i = u.owner 0 j ↔ Recording.label τ i = Recording.label τ j)
    (beginning : u.basis 0 = LinearMap.id)
    (blank : ∀ i j, Recording.label τ i = Recording.label τ j → u.contact 0 i j = 0) :
    CheckPoint τ u a (rowBits n a) π 0 (firstTape F n) π π := by
  have r : Internal (u.owner 0) (1 : Matrix (Fin n) (Fin n) F) := internal_id _
  have k : onChildren (u.owner 0) (transport 1 (u.contact 0)) = 0 := by
    rw [transport_one]
    ext i j
    by_cases d : u.owner 0 i = u.owner 0 j
    · rw [onChildren_same d];exact blank i j ((group i j).mp d)
    exact onChildren_diff d
  refine ⟨⟨bare β,1,LinearMap.id,small,cost,sides,fun i j e =>
    (group i j).mpr ((bare_pairs pair).2 i j e),r,isUnit_one,?_,?_,?_,0,?_⟩,?_⟩
  · intro i j v
    by_cases e : i = j
    · rw [e];exact rise j
    exact (v (Matrix.one_apply_ne e)).elim
  · exact internal_id _
  · rw [beginning];exact Pulls.ident _
  · rw [k];exact bare_book z a π full pair
  intro i
  simp [spanAt,partialSpan,Route.tall,firstTape]

/-! Use the actual run boundaries supplied by the postorder scan. An execution consists of one complete local invocation per nonempty interval. -/
section
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table} {init : Fin n → ℤ}

def blockSize (cuts : Postorder.Split.Table) (k : ℕ) := cut cuts (k+1) - cut cuts k

def Route.blockTop (u : Route F n Y) (cuts : Postorder.Split.Table) (k : ℕ) :=
  u.top (tip cuts k)

structure Schedule (u : Route F n Y) (color : Fin n → Bool) (m : ℕ)
    (cuts : Postorder.Split.Table) : Prop where
  rows : ∀ k < m, Row u color k
  blocks : Blocks m (fun k => (u.top k).val) cuts

namespace Schedule
variable (t : Schedule u color m cuts)
include t

theorem length (e : k < cuts.1) : cut cuts k + blockSize cuts k = cut cuts (k+1) :=
  Nat.add_sub_of_le (t.blocks.step k e).le

theorem interval (e : k < cuts.1) :
    Segment u color (cut cuts k) (blockSize cuts k) (u.blockTop cuts k) := by
  have r {j} (h : j < blockSize cuts k) : cut cuts k+j < cut cuts (k+1) := by
    rw [← t.length e]
    omega
  refine ⟨Nat.sub_pos_of_lt (t.blocks.step _ e),
    fun _ h => t.rows _ ((r h).trans_le (t.blocks.upper e)),?_⟩
  exact fun _ h => Fin.ext (t.blocks.same _ e _ (Nat.le_add_right _ _) (r h))

end Schedule

end

end

end NR53.Repair.Actual
