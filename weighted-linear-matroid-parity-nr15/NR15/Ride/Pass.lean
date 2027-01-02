import NR15.Ride.Sites

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ride


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR53.Phase NR53.Substitute.Pool NR15.Boundary
variable {b a : Port.Book F} {K J Z : Selection t.pairs}

open Locations
local notation "A" => t.array.matrix
local notation "U₀" => shadow t b K
local notation "S" => Snapshot.live (shadow t b K)
local notation "D" => Snapshot.dual (shadow t b K)
local notation "W₀" => markedCost t.charge (Snapshot.marks (shadow t b K))
variable {G : Locations t.rows (tree t b).1 (count (tree t b)+1)}
  {φ : Fin (count (tree t b)+1) → ℕ} {M : ℕ}
variable {y : Digit.Tail}
local notation "V₁" => shadow t (land b y) K

structure Pass (t : Stage F) (b : Port.Book F) (K : Selection t.pairs)
    (G : Locations t.rows (tree t b).1 (count (tree t b)+1))
    (φ : Fin (count (tree t b)+1) → ℕ) (M d : ℕ) (y : Digit.Tail) : Prop where
  sites : Sites t b K G φ
  ordinary : special t b = false
  stops : ∃ k, Extreme G (shadow t b K).live φ k ∧ d = min M (φ k)
  effect : (shadow t (land b y) K).dual =
    G.move (shadow t b K).dual (G.width (shadow t b K).live (fun i => min d (φ i)))
  inc : ∀ i ∈ (shadow t b K).live,
    (shadow t (land b y) K).dual.price i - (shadow t b K).dual.price i ≤ (d : ℤ)

variable (r : Pass t b K G φ M d y)
include r

theorem Pass.limit :
    ∃ k ∈ G.pick S, (∀ j ∈ G.pick S, φ k ≤ φ j) ∧ d = min M (φ k) := by
  obtain ⟨k,⟨v,w⟩,e⟩ := r.stops
  have u := mt r.sites.special.mpr (Bool.eq_false_iff.mp r.ordinary)
  rw [ite_eq_right u] at w
  exact ⟨k,v,w,e⟩

theorem Pass.common :
    (V₁).dual = G.move D (G.width S (fun _ => d)) ∧
      ∀ j ∈ G.pick S, d ≤ φ j := by
  obtain ⟨k,_,v,w⟩ := r.limit
  have j (i) (hi : i ∈ G.pick S) : d ≤ φ i := w.le.trans ((min_le_right _ _).trans (v i hi))
  refine ⟨?_,j⟩
  rw [r.effect]
  congr 1
  funext i
  unfold Locations.width
  split
  · exact min_eq_left (j i (by assumption))
  rfl

theorem Pass.well : Well t (land b y) K := by
  obtain ⟨e,z⟩ := r.common
  obtain ⟨l,w⟩ := r.sites.choices.apply (u:=fun _ => d)
    r.sites.forest.fits r.sites.well.prepared.valid z
  exact uniform r.sites.well r.sites.forest l w e

theorem Pass.shift : Tail.Shift A t.charge U₀ V₁ d (G.profit S (fun _ => d)) := by
  obtain ⟨m,q⟩ := r.common
  obtain ⟨l,_⟩ := r.sites.choices.apply (u:=fun _ => d)
    r.sites.forest.fits r.sites.well.prepared.valid q
  refine ⟨r.well.prepared.valid,rfl,rfl,rfl,?_,r.inc,?_,
    common_gain r.sites.forest.reduced (mt r.sites.special.mpr (Bool.eq_false_iff.mp r.ordinary)) _⟩
  · rw [vertices,vertices,m]
    exact Nat.succ_le_succ (card_le_card (moved_live ..))
  · rw [m]
    exact gains r.sites.forest.reduced l

theorem Pass.stop :
    d = M ∨ (V₁).vertices < (U₀).vertices ∨
      ∃ J T, Tight A W₀ (V₁).dual K S J T ∧ (S \ T).card = 2 := by
  by_cases e : d = M
  · exact Or.inl e
  obtain ⟨k,hk,_,j⟩ := r.limit
  obtain ⟨m,q⟩ := r.common
  have l := (r.sites.choices.apply (u:=fun _ => d) r.sites.forest.fits r.sites.well.prepared.valid q).1
  have g : d = φ k := j.trans (min_eq_right (le_of_not_ge fun l => e (j.trans (min_eq_left l))))
  have w := r.sites.choices.hit l hk g
  dsimp only at w
  rw [← m] at w
  right
  rcases w with ⟨i,hi,z⟩ | ⟨J,T,o,h⟩
  · left
    rw [vertices,vertices]
    apply Nat.succ_lt_succ
    apply card_lt_card
    refine ⟨m.symm ▸ moved_live G D (G.width S (fun _ => d)),fun b => ?_⟩
    exact (Prices.mem_live.mp (b (Prices.mem_live.mpr (r.sites.forest.fits.positive k i hi)))).ne' z
  exact Or.inr ⟨J,T,h,o.aug.2.2⟩



end NR15.Ride
