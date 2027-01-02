import NR53.ActivityProjection
import NR53.ActivityChange
import NR53.ActivityEqual
import NR53.ActivityInherit
import NR53.ActivityPotential

/-! The elementary price facts used for charging are consequences of the actual physical step, including simultaneous cancellations. -/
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

namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

section

include w
open Stages
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

include v
theorem price_gap :
    Activity.Travel w.guide.stage v.guide.stage (evalAt n x.1.1.1.2) w.price := by
  refine ⟨fun _ u _ h d => w.cooling u h d,?_,?_⟩
  · intro i l e k
    have b := w.changed_pin v l k
    have t := (w.cold_transfer v l b (fun j h _ => e ▸ h)).2.2
    refine ⟨?_,t⟩
    have z : v.guide.stage.pin i ∈ w.guide.stage.groupAt i := e.symm ▸ v.guide.stage.center i
    have u := (Stage.group_same z).trans b
    have f : w.guide.stage.pin (v.guide.stage.pin i) ≠ v.guide.stage.pin i :=
      (w.guide.stage.member.mp z).symm ▸ k
    have := w.pos
    simp only [price,Guide.advance,w.guide.speed,u,w.guide.stage.common,b,f,
      w.guide.stage.fixed,↓reduceIte,one_ne_zero,show (1:ℕ) ≠ 2 by decide,mul_neg,mul_one] at t
    omega
  · intro _ l e h
    exact (w.cold_transfer v l h (fun j t _ => e ▸ t)).1

end

/-! A nonlocal interruption of expansion at a newly chosen pivot merges two marked blocks. We need this for all axes, and separately for the row axes alone. -/
section

include w
open Stages
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

def Measures (γ : Fin n → Bool) (M : Finset (Fin n)) :=
  M = univ ∨ M = univ.filter (fun i => γ i = true)

omit w in
theorem Measures.row {γ : Fin n → Bool} (t : Measures γ M) (r : γ i = true) : i ∈ M := by
  rcases t with rfl|rfl
  · exact mem_univ _
  · exact mem_filter.mpr ⟨mem_univ _,r⟩

include v
theorem joins_mark (o : Ordered n x) (t : Measures w.dye M) (r : i ∈ M)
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
  rcases w.link v o i l e b with j|⟨_,f⟩
  · exact j.trans g
  rcases t with rfl|rfl
  · have m := Subset.antisymm a (fun j v => k j (mem_univ _) v)
    exact (w.stays i l).1.symm.trans ((Stage.same_pivot w.stays
      (w.arrives.joins v.prefer) l m i (v.guide.stage.origin i)).trans g)
  · rw [g,(mem_filter.mp r).2] at f; contradiction

end

/-! An interruption not paid by the local potential either joins two marked groups or separates two marked members. This applies to every step of the existing ordered walk. -/
section

include w
open Stages
open Phys Phys.Bands Packing
open Activity
variable {i : Fin n} {M : Finset (Fin n)}

include v
theorem splits_mark (o : Ordered n x) (t : Measures w.dye M) (r : i ∈ M)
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
  refine w.continuous v o g e (fun j a f => k j (t.row f) a) ?_ l h
  intro j m q
  apply k j _ m
  rw [h] at q
  rcases t with rfl|rfl
  · exact mem_univ _
  exact mem_filter.mpr ⟨mem_univ _,q.symm.trans (mem_filter.mp r).2⟩

theorem receipts (o : Ordered n x) (t : Measures w.dye M) :
    Receipts M w.guide.stage v.guide.stage (evalAt n x.1.1.1.2) w.price := by
  intro i r y e
  rcases y.1 with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨g,d⟩ := (w.activity v).expanding w.stays (w.arrives.joins v.prefer) l h y.2 e
    exact Or.inl (w.joins_mark v o t r l h g d)
  · obtain ⟨g,d⟩ := (w.activity v).shrinking (w.price_gap v) l h y.2 e
    exact Or.inr (w.splits_mark v o t r l h g d y.2)

theorem start_le (o : Ordered n x) (t : Measures w.dye M) :
    #(M.filter (begins w.guide.stage v.guide.stage)) +
      Activity.budget M v.guide.stage (evalAt n (hopBack x).1.1.1.2) ≤
      Activity.budget M w.guide.stage (evalAt n x.1.1.1.2) := by
  have e : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [e]
  exact (w.activity v).start ((w.activity v).no_gain (w.price_gap v)) (w.receipts v o t)

end

end Look

/-! Count actual maximal decreasing intervals by reading the computed speeds; include the first block, and stop even if the execution length bound has slack. -/
section
open Stages Phys Phys.Bands Activity
variable {M : Finset (Fin n)} {k : ℕ}

section

def moving (x : Cabinet F) (i : Fin n) := rateAt (contact x) i.val = -1

def incoming (M : Finset (Fin n)) (a : Fin n → Prop) (x : Cabinet F) :=
  #(M.filter fun i => ¬a i ∧ moving x i)

def intervals (M : Finset (Fin n)) (a : Fin n → Prop) (x : Cabinet F) : ℕ → ℕ
  | 0 => 0
  | k+1 => if leftTime x = 0 then 0 else
    incoming M a x + intervals M (moving x) (hopBack x) k

namespace Look
variable (w : Look R x P)
include w

theorem moving_iff (i) : moving x i ↔ Falling w.guide.stage i := by
  rw [moving,w.view.speed,w.guide.falls,w.guide.falling]

theorem first :
    incoming M (fun _ => False) x + Activity.budget M w.guide.stage (evalAt n x.1.1.1.2) ≤
      18 * #M := by
  have h : incoming M (fun _ => False) x = #(M.filter (Falling w.guide.stage)) := by
    unfold incoming
    congr 1
    ext i; simp [w.moving_iff]
  rw [h];exact Activity.initial .. 

theorem after_start (o : Ordered n x) (u : Measures w.dye M)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts) :
    incoming M (moving x) (hopBack x) +
      Activity.budget M v.guide.stage (evalAt n (hopBack x).1.1.1.2) ≤
      Activity.budget M w.guide.stage (evalAt n x.1.1.1.2) := by
  have h : incoming M (moving x) (hopBack x) = #(M.filter (begins w.guide.stage v.guide.stage)) := by
    unfold incoming
    congr 1
    ext i;simp [begins,w.moving_iff,v.moving_iff]
  rw [h];exact w.start_le v o u

theorem tail_count (o : Ordered n x) (u : Measures w.dye M) (k : ℕ) :
    intervals M (moving x) (hopBack x) k ≤
      Activity.budget M w.guide.stage (evalAt n x.1.1.1.2) := by
  induction k generalizing U H D R P x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [intervals]
    split
    · exact Nat.zero_le _
    next l =>
      obtain ⟨v⟩ := w.next.inspect (Nat.pos_of_ne_zero l)
      exact (Nat.add_le_add le_rfl (ih v (o.hop w) u)).trans (w.after_start o u v)

end Look

end

/-! P.19. Side-specific linear bounds for every finite prefix of the actual traversal, starting with any valid ordered stack of positive branches. -/
theorem Stacked.activity (d : Stacked R x P) (o : Ordered n x) (k : ℕ) :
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
      exact (Nat.add_le_add le_rfl (w.tail_count o t k)).trans w.first
    constructor
    · have r : Look.Measures w.dye (small n x.1.1.1.1.1.2) := by
        right;ext i;simp [Look.dye,side]
      simpa only [small_card d.root.data.bound] using a _ r
    · simpa only [card_univ,Fintype.card_fin] using a univ (.inl rfl)

end

end NR53.Front
