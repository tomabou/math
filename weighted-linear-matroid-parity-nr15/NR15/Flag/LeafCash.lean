import NR15.Flag.LeafCold
import NR15.Flag.LeafActivity
import NR53.ProjectTotal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
open Branched.Rescan.Period
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages
open Phys Phys.Bands Packing


open Activity
variable {i : Fin n} {M : Finset (Fin n)}
include v

theorem joins_mark_layer (o : Layered n x) (t : Measures w.dye M) (r : i ∈ M)
    (l : w.guide.stage.level i = 2) (h : w.guide.stage.pin i ≠ i)
    (g : v.guide.stage.pin i = i) (e : 3 ≤ (w.guide.stage.groupAt i).card) :
    splitAt M (hot w.guide.stage) (hot v.guide.stage) i := by
  have y := w.grows v i l
  refine ⟨(hot_at y).trans g,?_⟩
  by_contra! z
  have k (j) (u : j ∈ M) (m : j ∈ v.guide.stage.groupAt i) : j ∈ w.guide.stage.groupAt i :=
    (hot_part l).mp (z j u ((hot_part y).mpr m))
  have a := (w.activity v).larger l
  have b : w.guide.stage.marks w.dye i = v.guide.stage.marks w.dye i := by
    ext j
    simp only [Stage.marks,mem_filter]
    exact ⟨fun p => ⟨a p.1,p.2⟩,fun p => ⟨k j (t.row p.2) p.1,p.2⟩⟩
  apply h
  rcases w.join_layer v o i l e b with j|⟨_,f⟩
  · exact j.trans g
  rcases t with rfl|rfl
  · have m := Subset.antisymm a (fun j v => k j (mem_univ _) v)
    exact (w.stays i l).1.symm.trans ((Stage.same_pivot w.stays
      (w.arrives.joins v.prefer) l m i (v.guide.stage.origin i)).trans g)
  · rw [g,(mem_filter.mp r).2] at f; contradiction
theorem splits_mark_layer (o : Layered n x) (safe : w.reserve i → v.reserve i) (t : Measures w.dye M) (r : i ∈ M)
    (l : w.guide.stage.level i = 1) (h : w.guide.stage.pin i = i)
    (g : v.guide.stage.level i ≠ 2) (e : 3 ≤ (v.guide.stage.groupAt i).card)
    (u : ¬Falling v.guide.stage i) :
    splitAt M (cold v.guide.stage) (cold w.guide.stage) i := by
  have y : w.guide.stage.level i ≠ 2 := by omega
  refine ⟨(cold_at y).trans h,?_⟩
  by_contra! z
  have k (j) (b : j ∈ M) (m : j ∈ w.guide.stage.groupAt i) : j ∈ v.guide.stage.groupAt i :=
    (cold_part g).mp (z j b ((cold_part y).mpr m))
  apply u
  refine w.continuous_layer v o safe g e (fun j a f => k j (t.row f) a) ?_ l h
  intro j m q
  apply k j _ m
  rw [h] at q
  rcases t with rfl|rfl
  · exact mem_univ _
  exact mem_filter.mpr ⟨mem_univ _,q.symm.trans (mem_filter.mp r).2⟩

theorem receipts_layer (o : Layered n x) (t : Measures w.dye M) :
    Honored M w.guide.stage v.guide.stage (evalAt n x.1.1.1.2) w.price w.reserve v.reserve := by
  intro i r y e safe
  rcases y.1 with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨g,d⟩ := (w.activity v).expanding w.stays (w.arrives.joins v.prefer) l h y.2 e
    exact Or.inl (w.joins_mark_layer v o t r l h g d)
  · obtain ⟨g,d⟩ := (w.activity v).shrinking (w.price_gap v) l h y.2 e
    exact Or.inr (w.splits_mark_layer v o safe t r l h g d y.2)

theorem start_le_layer (o : Layered n x) (t : Measures w.dye M) :
    #(M.filter (begins w.guide.stage v.guide.stage)) +
      Activity.supply M v.guide.stage (evalAt n (hopBack x).1.1.1.2) v.reserve ≤
      Activity.supply M w.guide.stage (evalAt n x.1.1.1.2) w.reserve := by
  have e : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [e]
  exact (w.activity v).withdraw ((w.activity v).no_gain (w.price_gap v)) (w.reserve_back v) (w.receipts_layer v o t)
omit v in
theorem first_layer :
    incoming M (fun _ => False) x + Activity.supply M w.guide.stage (evalAt n x.1.1.1.2) w.reserve ≤
      18 * #M := by
  have h : incoming M (fun _ => False) x = #(M.filter (Falling w.guide.stage)) := by
    unfold incoming
    congr 1
    ext i; simp [w.moving_iff]
  rw [h];exact Activity.supply_bound .. 

omit v in
theorem after_start_layer (o : Layered n x) (u : Measures w.dye M)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts) :
    incoming M (moving x) (hopBack x) +
      Activity.supply M v.guide.stage (evalAt n (hopBack x).1.1.1.2) v.reserve ≤
      Activity.supply M w.guide.stage (evalAt n x.1.1.1.2) w.reserve := by
  have h : incoming M (moving x) (hopBack x) = #(M.filter (begins w.guide.stage v.guide.stage)) := by
    unfold incoming
    congr 1
    ext i;simp [begins,w.moving_iff,v.moving_iff]
  rw [h];exact w.start_le_layer v o u

omit v in
theorem tail_count_layer (o : Layered n x) (u : Measures w.dye M) (k : ℕ) :
    intervals M (moving x) (hopBack x) k ≤
      Activity.supply M w.guide.stage (evalAt n x.1.1.1.2) w.reserve := by
  induction k generalizing U H D R P x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [intervals]
    split
    · exact Nat.zero_le _
    next l =>
      obtain ⟨v⟩ := w.next.inspect (Nat.pos_of_ne_zero l)
      exact (Nat.add_le_add le_rfl (ih v (o.hop w) u)).trans (w.after_start_layer o u v)


omit v
def headFund_layer (M : Finset (Fin n)) :=
  Activity.supply M w.guide.stage (evalAt n x.1.1.1.2) w.reserve +
    #(M.filter fun i => w.guide.stage.level i ≠ 2)

theorem initial_fund_layer (M : Finset (Fin n)) :
    incoming M (fun _ => False) x + w.headFund_layer M ≤ 19 * #M := by
  rw [headFund_layer,← Nat.add_assoc]
  exact (Nat.add_le_add w.first_layer (card_filter_le _ _)).trans_eq (by ring)

include v
theorem draw_layer (t : Measures w.dye M) (o : Layered n x) :
    #(w.issueSet v M) + v.headFund_layer M ≤ w.headFund_layer M := by
  have a := w.after_start_layer o t v
  have b := w.issue_le v M
  unfold headFund_layer
  omega

omit v
theorem fresh_cap_layer (t : Measures w.dye M) (o : Layered n x) (k : ℕ) :
    freshTotal M x k ≤ w.headFund_layer M := by
  induction k generalizing U H D R P x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [freshTotal]
    split
    · exact Nat.zero_le _
    next e =>
      obtain ⟨v⟩ := w.next.inspect (Nat.pos_of_ne_zero (not_or.mp e).2)
      rw [w.fresh_set v]
      exact (Nat.add_le_add le_rfl (ih v t (o.hop w))).trans (w.draw_layer v t o)

end Look
open Activity

theorem Stacked.activity_layer (d : Stacked R x P) (o : Layered n x) (k : ℕ) :
    intervals (small n x.1.1.1.1.1.2) (fun _ => False) x k ≤ 18 * x.1.1.1.1.1.2 ∧
    intervals (univ : Finset (Fin n)) (fun _ => False) x k ≤ 18 * n := by
  cases k with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ k =>
    by_cases h : leftTime x = 0
    · simp [intervals,h]
    let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
    obtain ⟨w⟩ := d.inspect (Nat.pos_of_ne_zero h)
    have a (M) (t : Look.Measures w.dye M) :
        intervals M (fun _ => False) x (k+1) ≤ 18 * #M := by
      rw [intervals,ite_eq_right h]
      exact (Nat.add_le_add le_rfl (w.tail_count_layer o t k)).trans w.first_layer
    constructor
    · have r : Look.Measures w.dye (small n x.1.1.1.1.1.2) := by
        right;ext i;simp [Look.dye,side]
      simpa only [small_card d.root.data.bound] using a _ r
    · simpa only [card_univ,Fintype.card_fin] using a univ (.inl rfl)

theorem Stacked.issues_layer (d : Stacked R x P) (o : Layered n x) (k : ℕ) :
    freshTotal (small n x.1.1.1.1.1.2) x k ≤ 19*x.1.1.1.1.1.2 ∧
    freshTotal (univ : Finset (Fin n)) x k ≤ 19*n := by
  by_cases h : leftTime x = 0
  · cases k <;> simp [freshTotal,h]
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own k⟩)
  obtain ⟨w⟩ := d.inspect (Nat.pos_of_ne_zero h)
  have a (M) (t : Look.Measures w.dye M) : freshTotal M x k ≤ 19 * #M :=
    (w.fresh_cap_layer t o k).trans ((Nat.le_add_left _ _).trans (w.initial_fund_layer M))
  constructor
  · have r : Look.Measures w.dye (small n x.1.1.1.1.1.2) := by
      right;ext i;simp [Look.dye,side]
    simpa only [small_card d.root.data.bound] using a _ r
  · simpa only [card_univ,Fintype.card_fin] using a univ (.inl rfl)


end NR53.Front
