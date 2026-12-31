import NR53.UncutComplete
import NR53.UncutThin
import NR53.LookDepth
import NR53.UncutThrough

/-! The last stack has the actual depth at every axis. This property is preserved through every intervening pop. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}

theorem Chain.end_depth (d₀ : Chain J R z P t Q l k₀ fee)
    (x₀ : ∀ i, TrueDepth (piles n z i)) :
    ∀ i, TrueDepth (piles n (hopBack^[k₀] z) i) := by
  induction d₀ with
  | done => exact x₀
  | step e _ ih =>
    rw [Function.iterate_succ_apply]
    exact ih (StepView.next_depth e.seen x₀)

structure Completed (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (z : Cabinet F)
    (ans : Cabinet F × Grid F) : Prop where
  metadata : ans.1 = thin (conclude z)
  exhausted : leftTime (conclude z) = 0
  ordered : Ordered n (conclude z)
  height : ∀ i, TrueDepth (piles n (conclude z) i)
  table : ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
      (P : H → FamilyOut F (Fin n)), ∃ C M,
      Stacked R (conclude z) P ∧ Uncut A root (piles n (conclude z)) (Wedge.home R) D.B C M ∧
      Depicts (conclude z).1.1.1.1.1.2 C D.c ans.2

/-! Relating the observed output to the full logical walk, including the final bilinear identity and the source row. -/
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}

section
variable {a₃ : Track F} {g₃ : Device F} {a₄ : Film F} {s₃ : Pocket F}

theorem delivered {ρ : Mem ℕ} (d : Chain J R z P 0 Q l k₀ fee)
    (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Ordered n z) (b : Track.Entry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f)
    (h : Full J (track z n K₀ N₀ s₀ k₀ Q f ρ)) :
    Completed A root z (track z n K₀ N₀ s₀ k₀ Q f ρ).reportAtEnd := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  let a := track z n K₀ N₀ s₀ k₀ Q f ρ
  have e : hopBack^[k₀] z = conclude z := h.complete
  have u := d.end_depth b.depth
  rw [e] at u
  have p : (conclude z).1.1.1.1.1.2 = z.1.1.1.1.1.2 := by
    rw [← e]
    exact congrArg Prod.snd (dims z k₀)
  have v := d.table y (x.start (f:=f)) q g
  dsimp only at v
  rw [e] at v
  obtain ⟨U',H',i,D',R',P',C',M',y',q',g'⟩ := v
  have l' : l = a.pos a.stops := d.duration.2
  rw [l'] at g'
  refine ⟨rfl,?_,o.walk (Front.walk y),u,U',H',i,D',R',P',C',M',y',q',?_⟩
  · rw [← e];exact h.finished
  have r := x.rows
  have c := x.cols
  constructor
  · intro j
    have w := j.isLt
    exact (h.toSound.read_end (i:=0) (j:=j.val+1) (show 0 < K₀ by omega)
      (show j.val+1 < N₀ by omega)).trans (g'.source j)
  · intro j k t
    have w := k.isLt
    exact (h.toSound.read_end (i:=j.val+1) (j:=k.val+1) (show j.val+1 < K₀ by omega)
      (show k.val+1 < N₀ by omega)).trans (g'.value j k t)

theorem completed {ρ : Mem ℕ} (J : Issuer F) (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Ordered n z) (b : Track.Entry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    ∃ k Q, Full J (track z n K₀ N₀ s₀ k Q f ρ) ∧
      Completed A root z (track z n K₀ N₀ s₀ k Q f ρ).reportAtEnd := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨Q,l,k,c,h,a,e⟩ := finite_sequence J (Front.walk y) o 0
  have r := h.transfers.1
  rw [h.duration.2] at r
  have v : Full J (track z n K₀ N₀ s₀ k Q f ρ) := ⟨expose h x y o q g,b,a,r,e⟩
  exact ⟨k,Q,v,delivered h x y o b q g v⟩

end

/-! A common input-only volume for a long move. No bound on its duration relative to the row dimension is needed. -/
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

section

def units (K N s t : ℕ) := Mass.meterVolume K N s t * (logFactor N)^3

def horizon (δ : ℝ) (K N s t : ℕ) :=
  Windows.Pending.scale δ s * (units K N s t : ℝ)

/-- The horizon uses the event count in the proof of the run. The program receives neither it nor a tape. -/
def vol (a : Track F) := Mass.meterVolume a.high a.cols a.window a.stops
def totalUnits (a : Track F) := units a.high a.cols a.window a.stops
def bound (a : Track F) (δ : ℝ) := horizon δ a.high a.cols a.window a.stops

theorem log_one (a : Track F) : a.vol ≤ a.vol * logFactor a.cols :=
  Nat.le_mul_of_pos_right _ (logFactor_pos _)

theorem log_three (a : Track F) : a.vol * logFactor a.cols ≤ a.totalUnits := by
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _)

namespace Sound
variable (x₄ : a₃.Sound)
include x₄

theorem ht : 0 < a₃.high := by have := x₄.fit.rows;omega

theorem board_count : a₃.window*(a₃.high*a₃.cols) ≤ a₃.vol :=
  Nat.mul_le_mul_right _ (portions_board ..)

theorem duration_count :
    a₃.window*(a₃.stops*a₃.cols) ≤ a₃.vol := by
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right a₃.cols
    (portions_time a₃.stops x₄.fit.live x₄.fit.side)).trans_eq (Nat.mul_assoc _ _ _)

theorem board : a₃.high*a₃.cols ≤ a₃.vol :=
  (Nat.le_mul_of_pos_left _ x₄.fit.live).trans x₄.board_count

theorem time : a₃.stops*a₃.cols ≤ a₃.vol :=
  (Nat.le_mul_of_pos_left _ x₄.fit.live).trans x₄.duration_count

theorem columns : a₃.cols ≤ a₃.vol := (Nat.le_mul_of_pos_left _ x₄.ht).trans x₄.board
theorem log_width : logFactor a₃.wide ≤ logFactor a₃.cols :=
  logFactor_mono ((Nat.le_succ _).trans x₄.fit.cols)

theorem budget_bound (d : 0 < δ) : (a₃.totalUnits:ℝ) ≤ a₃.bound δ :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (Windows.Pending.one_scale d.le x₄.fit.live)

end Sound

end

/-! Both orientations of the ranked scans fit into the same volume, using three logarithmic factors in total. -/
namespace Sound
variable (x₄ : a₃.Sound)

include x₄

theorem all_hits :
    a₃.window * eventBudget a₃.wide a₃.start a₃.high a₃.cols a₃.stops ≤
    2313*(a₃.vol*logFactor a₃.cols) := by
  let s := a₃.window
  let t := a₃.stops
  let n := a₃.wide
  let L := logFactor a₃.cols
  have y : s*(t*(n+1)) ≤ a₃.vol :=
    (Nat.mul_le_mul_left s (Nat.mul_le_mul_left t x₄.fit.cols)).trans x₄.duration_count
  have g := x₄.board_count
  have z := a₃.log_one
  have u : a₃.top+1 ≤ a₃.high := by have := x₄.fit.rows;omega
  have k : 582+2*logFactor n ≤ 584*L := by
    have l : logFactor n ≤ L := x₄.log_width
    have p : 1 ≤ L := logFactor_pos _
    omega
  have e := Nat.mul_le_mul k
    ((Nat.mul_le_mul_left s (Nat.mul_le_mul u x₄.fit.cols)).trans g)
  rw [show 584*L*a₃.vol = 584*(a₃.vol*L) by ring] at e
  change s*(t*(n+1)+1728*(a₃.high*a₃.cols)+(582+2*logFactor n)*(a₃.top+1)*(n+1)) ≤ _
  rw [show s*(t*(n+1)+1728*(a₃.high*a₃.cols)+(582+2*logFactor n)*(a₃.top+1)*(n+1)) =
    s*(t*(n+1))+1728*(s*(a₃.high*a₃.cols))+(582+2*logFactor n)*(s*((a₃.top+1)*(n+1))) by ring]
  dsimp only [s,t,n,L] at *
  omega

theorem scan_bound (g : Device F) : a₃.scanBill g ≤ 2775600*g.rate*a₃.totalUnits := by
  have l : logFactor a₃.wide+1 ≤ 2*logFactor a₃.cols := by
    have := x₄.log_width
    have := logFactor_pos a₃.cols
    omega
  have x : a₃.capacity+1 ≤ 3*a₃.window := by
    have := x₄.fit.live
    unfold capacity
    omega
  have b := Nat.mul_le_mul_left (3*g.rate*100) (Nat.mul_le_mul x₄.all_hits (Nat.pow_le_pow_left l 2))
  refine (Nat.mul_le_mul_right _ x).trans ?_
  unfold scanUnits
  change _ ≤ 2775600*g.rate*(a₃.vol*(logFactor a₃.cols)^3)
  exact le_trans (le_of_eq (by ring)) (b.trans_eq (by ring))

theorem area_bound (d : 0 < δ) :
    a₃.areaCost δ ≤ 180*a₃.bound δ := by
  have q := a₃.log_one.trans a₃.log_three
  rw [areaCost,meterFee,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q)
    (zero_le_one.trans (Windows.Pending.one_scale d.le x₄.fit.live))) (by norm_num)

end Sound

end Track

end Timeline

end Uncut

end NR53.Phys
