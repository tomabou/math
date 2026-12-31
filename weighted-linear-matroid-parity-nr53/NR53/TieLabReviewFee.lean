import NR53.TieLabReviewSize

/-! Sum the widths and row counts over accepted components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}

section
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}

section
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

namespace Prepared
variable (t : Prepared D book α J side)

include t

theorem widths : ∑ k ∈ D.used, D.cols k ≤ D.width := by
  calc
    _ = ∑ k ∈ D.used, (widthSet n (D.mark k)).card := by
      apply sum_congr rfl
      intro k _
      obtain ⟨_,g⟩ := t.order k
      exact g.width.symm
    _ ≤ D.width := by
      rw [← card_biUnion t.apart,t.width]
      simpa using card_le_univ (D.used.biUnion (fun j => widthSet n (D.mark j)))

theorem heights : ∑ k ∈ D.used, D.height k ≤ D.rows := by
  calc
    _ = ∑ k ∈ D.used, (heightSet n (D.mark k) D.lit).card := by
      apply sum_congr rfl
      intro k _
      obtain ⟨_,g⟩ := t.order k
      exact g.rows.symm
    _ ≤ D.rows := by
      rw [← card_biUnion t.apart_lit,Data.rows,t.width]
      apply card_le_card
      intro i h
      obtain ⟨_,_,z⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z).2.2⟩

theorem pieces : D.used.card ≤ D.rows := by
  calc
    _ = ∑ _k ∈ D.used, 1 := by simp
    _ ≤ ∑ k ∈ D.used, D.height k := sum_le_sum fun _ h => t.used_height h
    _ ≤ D.rows := t.heights

end Prepared

/-! A local rewrite adds at most ten records per axis and six blocks per row. -/
theorem Focus.amount (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : Solves solver) :
    (series solver D j).1.1 ≤ 10*m ∧
      (series solver D j).2.1.1 ≤ 6*D.height j := by
  have a := f.active_rows
  unfold series Data.height
  rcases lt_or_ge D.cap (D.ids j).1.2 with h|h
  · rw [f.large h]
    refine ⟨f.copied.2.trans_le f.limits.1,?_⟩
    change D.blocks j ≤ _
    have w := f.limits.2
    omega
  rw [f.solve h]
  have v := (f.trace issuer g).2
  refine ⟨v.length.trans_le v.count,?_⟩
  exact v.blocks.trans (by omega)

theorem Prepared.sizes (t : Prepared D book α J side)
    (issuer : Issuer F) (g : Solves solver) (h : j < D.size) :
    (series solver D j).1.1 ≤ (if D.accept j then 10*D.cols j else 0) ∧
      (series solver D j).2.1.1 ≤ (if D.accept j then 6*D.height j else 0) := by
  by_cases u : D.accept j = true
  · obtain ⟨_,_,_,f⟩ := t.focus h u
    let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
    rw [ite_eq_left u,ite_eq_left u]
    exact f.amount issuer g
  rw [series,Review.item,ite_eq_right u,ite_eq_right u,ite_eq_right u]
  exact ⟨le_rfl,le_rfl⟩

/-! Bound the total records and compressed pages in the assembled output. -/
theorem Prepared.bounds (t : Prepared D book α J side)
    (issuer : Issuer F) (g : Solves solver) :
    (output solver D).1.1.1 ≤ 10*D.width ∧
      (output solver D).1.2.1.1 ≤ 6*D.rows := by
  rw [t.strip,(Splice.bounds ..).1,(Splice.bounds ..).2]
  have z {j : ℕ} := t.sizes (j:=j) issuer g
  constructor
  · calc
      _ ≤ ∑ k ∈ range D.size, if D.accept k then 10*D.cols k else 0 :=
        sum_le_sum fun _ h => (z (mem_range.mp h)).1
      _ = 10*∑ k ∈ D.used, D.cols k := by rw [Data.used,← sum_filter,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ t.widths
  calc
    _ ≤ ∑ k ∈ range D.size, if D.accept k then 6*D.height k else 0 :=
      sum_le_sum fun _ h => (z (mem_range.mp h)).2
    _ = 6*∑ k ∈ D.used, D.height k := by rw [Data.used,← sum_filter,Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ t.heights

end

/-! Charge a fixed width scan on each tested page and sparse work only at accepted pages. -/
section
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}
variable {E : ℕ}

def weight (E n c : ℕ) :=
  ((c:ℝ)+1)^3 * ((logFactor n:ℝ)+1)^2 * (logFactor (allot n):ℝ)^E

def cost (E n a c : ℕ) :=
  220*((n:ℝ)+1)*((a:ℝ)+1) + 2*((n:ℝ)+1)*weight E n c

def extra (E : ℕ) (D : Data F) (k : ℕ) :=
  80*((D.cols k:ℝ)+1)*((D.rows:ℝ)+1) +
  8*((D.height k:ℝ)+1)*((D.width:ℝ)+1) +
  ((D.cols k:ℝ)+1)*weight E D.width D.cap

def step (E : ℕ) (D : Data F) (k : ℕ) :=
  7*((D.width:ℝ)+1) + if D.accept k then extra E D k else 0

theorem weight_nonneg (E n c : ℕ) : 0 ≤ weight E n c := by
  unfold weight
  positivity

theorem extra_nonneg (E : ℕ) (D : Data F) (k : ℕ) : 0 ≤ extra E D k := by
  unfold extra weight
  positivity

theorem base_le (E : ℕ) (D : Data F) (k : ℕ) : 7*((D.width:ℝ)+1) ≤ step E D k := by
  apply le_add_of_nonneg_right
  split
  · exact extra_nonneg ..
  exact le_rfl

theorem step_width (E : ℕ) (D : Data F) (k : ℕ) : (D.width:ℝ)+1 ≤ step E D k :=
  le_trans (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 7)) (base_le ..)

theorem step_pos (E : ℕ) (D : Data F) (k : ℕ) : 1 ≤ step E D k :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (step_width ..)

theorem cost_room (E n a c : ℕ) : (n:ℝ)+1 ≤ cost E n a c := by
  unfold cost weight
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem extra_le (u : D.accept k = true) : extra E D k ≤ step E D k := by
  rw [step,ite_eq_left u]
  exact le_add_of_nonneg_left (by positivity)

end

end

/-! A call-independent input predicate and the two aggregate size bounds. -/
section
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}
variable {E : ℕ}

def Ready (D : Data F) :=
  ∃ (r p n : ℕ) (_ : NeZero n) (S : Selection r) (book : Layout p S n)
    (α : Spin.Structure (Fin n)) (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool),
    Prepared D book α J side

theorem Prepared.ready [NeZero n] (t : Prepared D book α J side) : Ready D :=
  ⟨_,_,_,inferInstance,_,book,α,J,side,t⟩

namespace Ready
variable (z : Ready D)
include z

theorem short : D.size ≤ 4*D.rows+2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := z
  exact q.short

theorem step_count (E k : ℕ) : (D.size:ℝ)+1 ≤ step E D k := by
  have h := z.short
  have t : D.rows ≤ D.width := Data.bound
  refine le_trans ?_ (base_le ..)
  exact_mod_cast (by omega : D.size+1 ≤ 7*(D.width+1))

theorem sums : (∑ k ∈ D.used, ((D.cols k:ℝ)+1)) ≤ 2*((D.width:ℝ)+1) ∧
    (∑ k ∈ D.used, ((D.height k:ℝ)+1)) ≤ 2*((D.rows:ℝ)+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := z
  have h := q.pieces
  have b := q.widths
  have c := q.heights
  have t : D.rows ≤ D.width := Data.bound
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  exact_mod_cast (by omega :
    (∑ k ∈ D.used, D.cols k) + D.used.card ≤ 2*(D.width+1) ∧
      (∑ k ∈ D.used, D.height k) + D.used.card ≤ 2*(D.rows+1))

end Ready

end

/-! Sum all accepted and skipped charges over the actual page sequence. -/
section
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}
variable {E : ℕ}

theorem Ready.total (z : Ready D) (E : ℕ) :
    ∑ k ∈ range D.size, step E D k ≤ cost E D.width D.rows D.cap := by
  have a : (D.size:ℝ) ≤ 4*((D.rows:ℝ)+1) :=
    by exact_mod_cast (by have h := z.short;omega : D.size ≤ 4*(D.rows+1))
  have q : ∑ k ∈ D.used, extra E D k =
      80*(∑ k ∈ D.used, ((D.cols k:ℝ)+1))*((D.rows:ℝ)+1) +
      8*(∑ k ∈ D.used, ((D.height k:ℝ)+1))*((D.width:ℝ)+1) +
      (∑ k ∈ D.used, ((D.cols k:ℝ)+1))*weight E D.width D.cap := by
    simp only [extra,← sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  unfold step
  rw [sum_add_distrib,← sum_filter,sum_const,card_range,nsmul_eq_mul]
  rw [← Data.used,q]
  have w := weight_nonneg E D.width D.cap
  have l := z.sums.1
  have r := z.sums.2
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right a (by positivity))
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num)) (by positivity)))
      (mul_le_mul_of_nonneg_right l w))) ?_
  unfold cost
  rw [← sub_nonneg]
  ring_nf
  positivity

end

/-! A compressed relay costs one term per local record and one per touched axis-block cell. -/
section
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}
variable {E : ℕ}

theorem Data.column_bound (D : Data F) (j : ℕ) : D.cols j ≤ D.width :=
  Restart.sort_bound _ _ _

theorem Ready.row_bound (z : Ready D) (u : j ∈ D.used) :
    D.height j ≤ D.rows := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := z
  exact le_trans (single_le_sum (f:=D.height) (fun _ _ => Nat.zero_le _) u) q.heights

def reserve (E n a m c b : ℕ) :=
  80*((m:ℝ)+1)*((a:ℝ)+1) + 8*((c:ℝ)+1)*((n:ℝ)+1) + ((m:ℝ)+1)*weight E n b

theorem relay_reserve {req : Relay.Request F}
    (h : Relay.count req ≤ 10*m)
    (t : req.1.1.2.1.1 ≤ 4*a+2)
    (l : req.1.2.2 ≤ 4*c+2)
    (n₀ : req.2.1 ≤ n) :
    Relay.price req ≤ reserve E n a m c b := by
  have ha : (Relay.count req:ℝ)+1 ≤ 10*((m:ℝ)+1) :=
    by exact_mod_cast (by omega : Relay.count req+1 ≤ 10*(m+1))
  have hb : (req.1.1.2.1.1:ℝ)+1 ≤ 4*((a:ℝ)+1) :=
    by exact_mod_cast (by omega : req.1.1.2.1.1+1 ≤ 4*(a+1))
  have hc : (req.1.2.2:ℝ)+1 ≤ 4*((c:ℝ)+1) :=
    by exact_mod_cast (by omega : req.1.2.2+1 ≤ 4*(c+1))
  have hd : (req.2.1:ℝ)+1 ≤ (n:ℝ)+1 := by gcongr
  refine (add_le_add (mul_le_mul ha hb (by positivity) (by positivity))
    (mul_le_mul hc hd (by positivity) (by positivity))).trans ?_
  rw [reserve]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (weight_nonneg ..))
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem relay_le (u : D.accept j = true) {req : Relay.Request F}
    (h : Relay.count req ≤ 10*D.cols j)
    (t : req.1.1.2.1.1 ≤ 4*D.rows+2)
    (l : req.1.2.2 ≤ 4*D.height j+2)
    (n₀ : req.2.1 ≤ D.width) :
    Relay.price req ≤ step E D j :=
  le_trans (relay_reserve h t l n₀) (extra_le u)

/-! Account for a clipped interval, a copy, and an expanded repaired interval. -/
namespace Ready
variable (z : Ready D) (u : j ∈ D.used)

include z u

theorem local_size :
    Relay.count (shrink D j (D.blocks j) (D.ids j)) ≤ 10*D.cols j ∧
      D.blocks j ≤ 4*D.height j+2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := z
  obtain ⟨_,_,_,f⟩ := q.focus (Data.live.mp u).1 (Data.live.mp u).2
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  rw [f.count]
  exact f.limits

theorem shrink_le : Relay.price (shrink D j (D.blocks j) (D.ids j)) ≤ step E D j :=
  relay_le (Data.live.mp u).2 (z.local_size u).1 z.short (z.local_size u).2 (D.column_bound j)

theorem copy_le : Relay.price (Relay.copy D.file D.runs j (D.blocks j) D.width) ≤ step E D j :=
  relay_le (Data.live.mp u).2 (z.local_size u).1 z.short (z.local_size u).2 le_rfl

theorem grow_le (v : Report (D.cols j) (D.height j) result) :
    Relay.price (grow D.width (D.ids j) result) ≤ step E D j := by
  apply relay_le (Data.live.mp u).2 _ _ v.blocks le_rfl
  · exact (Relay.count_expand v.good).trans_le v.count
  exact v.blocks.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (z.row_bound u)) _)

end Ready

/-! The cubic local row factor is allowed only on a branch within the cap. -/
theorem weight_bound {r₀ r₁ s₀ s₁ : ℕ} (p : c ≤ d) (q : r₀ ≤ r₁) (u : s₀ ≤ s₁) :
    ((c:ℝ)+1)^3*((r₀:ℝ)+1)^2*(s₀:ℝ)^E ≤
    ((d:ℝ)+1)^3*((r₁:ℝ)+1)^2*(s₁:ℝ)^E := by
  gcongr

theorem volume_reserve (b : m ≤ n) (s : c ≤ d) :
    Sparse.volume E m c ≤ reserve E n a m c d := by
  have g := logFactor_mono b
  have h := logFactor_mono (show allot (m) ≤ allot n from
    Nat.mul_le_mul_left _ (Nat.add_le_add_right b _))
  calc
    _ = ((m:ℝ)+1)*weight E (m) (c) := by
      unfold Sparse.volume tariff rate weight
      ring
    _ ≤ ((m:ℝ)+1)*weight E n d :=
      mul_le_mul_of_nonneg_left (weight_bound s g h) (by positivity)
    _ ≤ _ := by
      rw [reserve]
      exact le_add_of_nonneg_left (by positivity)

theorem display_reserve (b : m ≤ n) :
    (c:ℝ)*m ≤ reserve E n a m c d := by
  calc
    _ ≤ (c:ℝ)*n := by gcongr
    _ ≤ reserve E n a m c d := by
      rw [reserve]
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (weight_nonneg ..))
      rw [← sub_nonneg]
      ring_nf
      positivity

theorem volume_le (u : D.accept j = true) (s : D.height j ≤ D.cap) :
    Sparse.volume E (D.cols j) (D.height j) ≤ step E D j :=
  le_trans (volume_reserve (D.column_bound j) s) (extra_le u)

theorem display_le (u : D.accept j = true) :
    (D.height j:ℝ)*D.cols j ≤ step E D j :=
  le_trans (display_reserve (D.column_bound j)) (extra_le u)

/-! A single call covers both its certified sparse transcript and the cost of joining the patch. -/
def localInput (D : Data F) (j : ℕ) :=
  problem D j (D.blocks j) (D.ids j)

theorem Ready.trace (z : Ready D) (u : j ∈ D.used) (issuer : Issuer F) (g : Solves solver) :
    Sparse.Trace (D.cols j) (D.height j) (localInput D j) (solver (localInput D j)) ∧
      Report (D.cols j) (D.height j) (solver (localInput D j)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := z
  obtain ⟨_,_,_,f⟩ := q.focus (Data.live.mp u).1 (Data.live.mp u).2
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact f.trace issuer g

theorem Ready.fee (z : Ready D) (t : j < D.size) (issuer : Issuer F) (g : Solves solver) :
    Splice.fee (item solver D j).1 ≤ step E D j := by
  by_cases h : D.accept j = true
  · have u := Data.live.mpr ⟨t,h⟩
    rw [item,ite_eq_left h,act]
    split
    · exact (Splice.issued_le _).trans (z.copy_le u)
    exact (Splice.issued_le _).trans (z.grow_le u (z.trace u issuer g).2)
  rw [item,ite_eq_right h]
  exact (Splice.vacant_le D.width).trans_le (step_width ..)

end

end NR53.Repair.Actual.Forest.Review
