import NR15.Tier.WkDistances
import NR53.RibbonGroups
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}


theorem hit_once (q : RunsTo u color m)
    (z : ∀ k < m, HalfOpen u k) (e : k < t) (b : t < m)
    (constant : ∀ l, k ≤ l → l ≤ t → u.top l = u.top k)
    (r : u.col k i ≠ 0) (r' : u.col t i ≠ 0) : False := by
  let l := t-k
  have a : k+l = t := by unfold l;omega
  have d : Segment u color k l (u.top k) :=
    ⟨by omega,fun o w => q _ (by omega),fun o w => constant _ (by omega) (by omega)⟩
  have f := q k (e.trans b)
  have g := q t b
  have ne : i ≠ u.top k := by intro h; apply r;rw [h,f.off]
  have x : u.first k l i = 0 :=
    Nat.eq_zero_of_le_zero (u.first_le d.positive (show i ∈ u.zone (k+0) from (f.support i r).1))
  have h₁ := (g.support i r').2.2
  have h₂ := z k (e.trans b) i r
  rw [constant _ e.le le_rfl,← a,d.price,outerPrices,outerPrices,ite_eq_left rfl,ite_eq_right ne,
     Route.delay,x,u.now_zero] at h₁
  have h₃ : (u.dur k:ℤ) ≤ u.now k l := by
    have r := u.now_mono k d.positive
    simpa only [Route.now_next,u.now_zero,zero_add,Nat.add_zero] using r
  omega

def SparseAt (u : Route F n Y) (color : Fin n → Bool) (m : ℕ) :=
  ∀ i k t, k < m → t < m → u.col k i ≠ 0 → u.col t i ≠ 0 →
    (∀ j, color j = true → (j ∈ u.zone k ↔ j ∈ u.zone t)) → k = t

open NR53.Branched.Reduce NR53.Phys.Bands
variable {lit : Mem Bool}

theorem compact_once (q : RunsTo u (colors n lit) m) (z : ∀ k < m, HalfOpen u k)
    (v : Compact n lit κ) (a : κ.1 = m)
    (key : ∀ k < m, ∀ i, i ∈ u.zone k ↔ i ∈ Peel.zone n κ k)
    (head : ∀ k < m, (u.top k).val = (fetch κ k).1.1)
    (e : k < t) (b : t < m) (r : u.col k i ≠ 0) (r' : u.col t i ≠ 0)
    (h : ∀ j, colors n lit j = true → (j ∈ u.zone k ↔ j ∈ u.zone t)) : False := by
  have g := e.trans b
  have f : badge n lit κ k = badge n lit κ t := by
    refine Prod.ext ?_ ?_
    · ext j
      rw [badge,badge]
      dsimp only
      rw [in_rows,in_rows,← key _ g,← key _ b]
      exact and_congr_left (h j)
    change lit (fetch κ k).1.1 = lit (fetch κ t).1.1
    rw [← head k g,← head t b]
    exact ((q _ g).support i r).2.1.symm.trans ((q _ b).support i r').2.1
  apply hit_once q z e b _ r r'
  intro l w y
  have d := v.convex (b.trans_eq a.symm) w y f
  apply Fin.ext
  rw [head _ (y.trans_lt b),head _ g]
  exact (v.same ((y.trans_lt b).trans_eq a.symm) w d).2.symm

theorem compact_sparse (q : RunsTo u (colors n lit) m) (z : ∀ k < m, HalfOpen u k)
    (v : Compact n lit κ) (a : κ.1 = m)
    (key : ∀ k < m, ∀ i, i ∈ u.zone k ↔ i ∈ Peel.zone n κ k)
    (head : ∀ k < m, (u.top k).val = (fetch κ k).1.1) :
    SparseAt u (colors n lit) m := by
  intro i k t x y r r' h
  rcases lt_trichotomy k t with e|e|e
  · exact (compact_once q z v a key head e y r r' h).elim
  · exact e
  exact (compact_once q z v a key head e x r' r (fun j s => (h j s).symm)).elim

end NR15.Radius
