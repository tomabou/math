import NR15.Flag.LeafFetch
import NR53.UncutExtraCost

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
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}

theorem Passage.end_depth (d₀ : Passage J R z P t Q l k₀ fee)
    (x₀ : ∀ i, TrueDepth (piles n z i)) :
    ∀ i, TrueDepth (piles n (hopBack^[k₀] z) i) := by
  induction d₀ with
  | done => exact x₀
  | step e _ ih =>
    rw [Function.iterate_succ_apply]
    exact ih (StepView.next_depth e.seen x₀)

structure LayerCompleted (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (z : Cabinet F)
    (ans : Cabinet F × Grid F) : Prop where
  metadata : ans.1 = thin (conclude z)
  exhausted : leftTime (conclude z) = 0
  ordered : Layered n (conclude z)
  height : ∀ i, TrueDepth (piles n (conclude z) i)
  table : ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
      (P : H → FamilyOut F (Fin n)), ∃ C M,
      Stacked R (conclude z) P ∧ Uncut A root (piles n (conclude z)) (Wedge.home R) D.B C M ∧
      Depicts (conclude z).1.1.1.1.1.2 C D.c ans.2

namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}

section
variable {a₃ : Track F} {g₃ : LayerDevice F} {a₄ : Film F} {s₃ : Pocket F}

theorem delivered_layer {ρ : Mem ℕ} (d : Passage J R z P 0 Q l k₀ fee)
    (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Layered n z) (b : Track.LayerEntry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f)
    (h : LayerFull J (track z n K₀ N₀ s₀ k₀ Q f ρ)) :
    LayerCompleted A root z (track z n K₀ N₀ s₀ k₀ Q f ρ).reportAtEnd := by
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
    exact (h.toLayerSound.read_end (i:=0) (j:=j.val+1) (show 0 < K₀ by omega)
      (show j.val+1 < N₀ by omega)).trans (g'.source j)
  · intro j k t
    have w := k.isLt
    exact (h.toLayerSound.read_end (i:=j.val+1) (j:=k.val+1) (show j.val+1 < K₀ by omega)
      (show k.val+1 < N₀ by omega)).trans (g'.value j k t)

theorem completed_layer {ρ : Mem ℕ} (J : Issuer F) (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Layered n z) (b : Track.LayerEntry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) :
    ∃ k Q, LayerFull J (track z n K₀ N₀ s₀ k Q f ρ) ∧
      LayerCompleted A root z (track z n K₀ N₀ s₀ k Q f ρ).reportAtEnd := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨Q,l,k,c,h,a,e⟩ := finite_sequence_layer J (Front.walk y) o 0
  have r := h.transfers.1
  rw [h.duration.2] at r
  have v : LayerFull J (track z n K₀ N₀ s₀ k Q f ρ) := ⟨expose_layer h x y o q g,b,a,r,e⟩
  exact ⟨k,Q,v,delivered_layer h x y o b q g v⟩

end

namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

section

namespace LayerSound
variable (x₄ : a₃.LayerSound)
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

end LayerSound

end

namespace LayerSound
variable (x₄ : a₃.LayerSound)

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

theorem scan_bound (g : LayerDevice F) : a₃.scanBill_layer g ≤ 2775600*g.rate*a₃.totalUnits := by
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

end LayerSound

end Track

end Timeline

end Uncut

end NR53.Phys

end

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
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : LayerDevice F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

namespace LayerSound
variable (x₄ : a₃.LayerSound)

include x₄

theorem overhead_bound :
    a₃.opening+1+a₃.stops*(a₃.wide+1) ≤ 68*a₃.totalUnits := by
  have m := (Nat.mul_le_mul_left a₃.stops x₄.fit.cols).trans x₄.time
  have v := a₃.log_one
  have q := v.trans a₃.log_three
  have g : setupTime (initial a₃.start).1.1 (initial a₃.start).1.2.1 ≤
      60*a₃.totalUnits := by
    refine x₄.geometry.init.trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ x₄.board).trans a₃.log_three)
  have u := x₄.fit.fit
  have b := x₄.columns
  have z := x₄.ht
  unfold opening
  omega

theorem issue_bound (J : Issuer F) :
    issueFee J a₃.wide a₃.top a₃.stops ≤ J.C*56*a₃.totalUnits := by
  rw [issueFee,mul_assoc J.C]
  refine Nat.mul_le_mul_left _ ?_
  have e : a₃.wide+2 ≤ 2*a₃.cols := by have := x₄.fit.cols;omega
  have u : a₃.top+1 ≤ a₃.high := by have := x₄.fit.rows;omega
  refine (Nat.mul_le_mul (Nat.add_le_add (le_rfl)
    (Nat.mul_le_mul_left 20 u)) e).trans ?_
  rw [show (8*a₃.stops+20*a₃.high)*(2*a₃.cols) =
    16*(a₃.stops*a₃.cols)+40*(a₃.high*a₃.cols) by ring]
  have q := a₃.log_one.trans a₃.log_three
  have h := x₄.time
  have v := x₄.board
  omega

theorem clock_bound (c : ℕ) :
    clockFee c a₃.high a₃.cols a₃.window a₃.stops ≤ (c+1)*20760*a₃.totalUnits := by
  have a := x₄.duration_count
  have b := x₄.board_count
  have m : 2*(a₃.window*(a₃.stops*a₃.cols))+1728*(a₃.window*(a₃.high*a₃.cols)) ≤
      1730*a₃.vol := by omega
  rw [clockFee,mul_assoc (c+1),mul_assoc (c+1)]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_left 20760 a₃.log_three)
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (12*logFactor a₃.cols) m).trans_eq
    (by ring))

end LayerSound

def multiple_layer (J : Issuer F) (g : LayerDevice F) (c : ℕ) :=
  68 + 180 + (c+1)*20760 + J.C*56 + 2775600*g.rate

theorem dominated_layer {k l : ℕ} (b : k ≤ l*a₃.totalUnits) (v : a₃.LayerSound) (d : 0 < δ) :
    (k:ℝ) ≤ (l:ℝ)*a₃.bound δ := by
  refine (Nat.cast_le.mpr b).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (v.budget_bound d) (by positivity)

theorem allowance_le_layer (d : 0 < δ) (u : LayerRecorded J a₃) (g : LayerDevice F) (c : ℕ) :
    a₃.allowance_layer J g δ c ≤ (multiple_layer J g c:ℝ)*a₃.bound δ := by
  have v := u.toLayerSound
  have b := dominated_layer (v.overhead_bound) v d
  have a := v.area_bound d
  have l := dominated_layer (v.clock_bound c) v d
  have m := dominated_layer (v.issue_bound J) v d
  have n := dominated_layer (v.scan_bound g) v d
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at b
  have f : (multiple_layer J g c:ℝ) =
      ((68:ℕ):ℝ) + 180 + (((c+1)*20760:ℕ):ℝ) + ((J.C*56:ℕ):ℝ) + ((2775600*g.rate:ℕ):ℝ) := by
    simp only [multiple_layer,Nat.cast_add,Nat.cast_ofNat]
  unfold allowance_layer
  rw [f,add_mul,add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add b a) l) m) n

theorem regular_layer (d : 0 < δ) (v : ∀ i, LayerFull J (A₃ i)) :
    Paid F (fun i => (A₃ i).launch) (fun i => (A₃ i).reportAtEnd)
      (fun i => (A₃ i).bound δ) := by
  obtain ⟨p,c,e⟩ := Relay.engine F
  obtain ⟨g,h⟩ := direct_layer F
  exact (through_layer d v e h).grow (multiple_layer J g c) (fun i => allowance_le_layer d (v i).recorded g c)

end Track
end Timeline
end Uncut

end NR53.Phys

end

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
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}

section
open Timeline

namespace Timeline

theorem LayerFull.measured {a : Track F} (v : LayerFull J a) :
    steps a.start = a.stops :=
  visit_exact v.duration (Track.positive_steps v.script) v.finished

end Timeline

def LayerRealizesBound (σ : Cabinet F → ℕ) (δ : ℝ) (p : Code F (Track.Launch F) (Cabinet F × Grid F))
    (c : ℕ) : Prop :=
  ∀ {n K N s : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {z : Cabinet F} {f : Grid F} {ρ : Mem ℕ}
    {A C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
    {M : (Fin n → F) →ₗ[F] (Fin n → F)},
    Padding z.1.1.1.1.1.2 n K N s → Stacked R z P → Layered n z → Track.LayerEntry n z ρ →
    Uncut A root (piles n z) (Wedge.home R) D.B C M → Depicts z.1.1.1.1.1.2 C D.c f →
    ∃! r : (Cabinet F × Grid F) × ℕ, Returns p (arguments z n K N s (f,ρ)) r.1 r.2 ∧
      LayerCompleted A root z r.1 ∧ (r.2:ℝ) ≤ c * moveTime δ K N s (σ z)

theorem long_move_at_layer (F : Type) [Field F] [DecidableEq F] (d : 0 < δ)
    (σ : Cabinet F → ℕ) (l : ∀ z, steps z ≤ σ z) :
    ∃ (p : Code F (Track.Launch F) (Cabinet F × Grid F)) (c : ℕ), 0 < c ∧ LayerRealizesBound σ δ p c := by
  obtain ⟨J⟩ := issuer F
  let I := {a : Track F // Timeline.LayerFull J a}
  obtain ⟨p,c,h⟩ := Track.regular_layer (A₃:=fun i : I => i.val) d (J:=J) (fun i => i.property)
  refine ⟨p,c+1,Nat.succ_pos _,?_⟩
  intro n K N s U H inst D R P z f ρ A C root M x y o b q g
  obtain ⟨k,Q,v,r⟩ := Timeline.completed_layer J x y o b q g
  have w := h ⟨_,v⟩
  refine ⟨p.run (arguments z n K N s (f,ρ)),⟨rfl,?_,?_⟩,fun _ e => Eq.symm e.1⟩
  · exact w.1.symm ▸ r
  · have eq : steps z = k := v.measured
    have p : k ≤ σ z := eq ▸ l z
    have m : moveTime δ K N s k ≤ moveTime δ K N s (σ z) := moveTime_mono δ K N s p
    exact w.2.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _)) m
      (by change 0 ≤ moveTime δ K N s k; unfold moveTime; positivity) (by positivity))

theorem long_move_events_layer (F : Type) [Field F] [DecidableEq F] (d : 0 < δ) :
    ∃ (p : Code F (Track.Launch F) (Cabinet F × Grid F)) (c : ℕ), 0 < c ∧ LayerRealizesBound steps δ p c := by
  exact long_move_at_layer F d steps (fun _ => le_rfl)

end

namespace Extra
variable {i₄ j₄ k₄ : ℕ} {v₄ : Fin n → F} {f₄ : Grid F}

theorem enter_layer (w : Look R z P) (q : At i₄ v₄ f) (l : z.1.1.1.1.1.2+1 ≤ i₄)
    (h : Denotes z n b₁) (v : Held.Frame F) (a : Layered n z) :
    let c := control z v b₁
    At i₄ (w.guide.pullRow v₄) (values (requestTape t c) f (leading c)) := by
  have y := crossing_before_layer w h v a
  have e : values (beforePart t (control z v b₁)) f (cutSize (control z v b₁)) = f := by
    rw [beforePart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  dsimp only [requestTape,leading]
  rw [second_values,e,inwardSteps,two_eq,(local_eq h v).1,stops_eq h]
  rw [← pull w]
  exact on_row (enter_correct w h v) w.state.root.data.bound l q

theorem leave_layer (w : Look R z P) (q : At i₄ v₄ f) (l : z.1.1.1.1.1.2+1 ≤ i₄)
    (h : Denotes z n b₁) (v : Held.Frame F) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (a : Layered n z) :
    At i₄ (w.peel.ray v₄)
      (values (resumeTape t (backInput z v b₁ r₀) (owners (hopBack z))) f
        (trailing (control z v b₁))) := by
  have y := crossing_after_layer w h v a
  have e (B : Grid F) : values (afterPart t (control z v b₁) (owners (hopBack z))) B
      (cutSize (control z v b₁)) = B := by
    rw [afterPart,cutSize,(local_eq h v).1,(local_eq h v).2]
    exact (section_ok y.refines y.fine y.coarse).values
  rw [resumeTape,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,trailing,second_values,e,
    outwardSteps,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,two_eq,
    (local_eq h v).1,stops_eq h]
  have d : w.peel.ray v₄ =
      fun i => v₄ i + w.peel.coeff i * v₄ (w.guide.stage.pin i) :=
    funext (w.peel.ray_at v₄)
  rw [d]
  exact on_row (leave_correct w h v r) w.state.root.data.bound l q

theorem together_layer (e : Bunch R z P) (r : k₄ < z.1.2.1)
    (l : z.1.1.1.1.1.2+1 ≤ i₄) (q : At i₄ (trialRow n z.1 k₄) f) :
    At i₄ (trialRow n (hopBack z).1 k₄) (values (e.tape J t) f e.size) := by
  have b := J.agrees t z e.source e.pocket e.head
  rw [e.seen.trial k₄ r,Bunch.tape,Bunch.size,b.values le_rfl]
  unfold traceTape eventTape spanOf
  rw [show (backInput z e.source e.pocket e.head).1 = control z e.source e.pocket by rfl,second_values]
  exact leave_layer e.seen (enter_layer e.seen q l e.cut e.source e.order) l e.cut e.source e.known e.order

theorem one_layer (e : Bunch R z P) (q : Auxiliary n z f) :
    Auxiliary n (hopBack z) (values (e.tape J t) f e.size) :=
  fun k r => together_layer e r (Nat.le_add_right _ _) (q k r)

theorem all_layer (d : Passage J R z P t Q l k₀ fee) (q : Auxiliary n z f) :
    Auxiliary n (hopBack^[k₀] z) (values Q f l) := by
  induction d generalizing f with
  | done => exact q
  | @step _ _ _ _ _ _ _ t _ _ _ _ e _ ih =>
    rw [Function.iterate_succ_apply,second_values]
    exact ih (one_layer e q)

theorem presented_layer {ρ : Mem ℕ} (d : Passage J R z P 0 Q l k₀ fee) (q : Auxiliary n z f)
    (x : Space z K₀) (v : Timeline.LayerFull J (Timeline.track z n K₀ N₀ s₀ k₀ Q f ρ)) :
    Auxiliary n (conclude z) (Timeline.track z n K₀ N₀ s₀ k₀ Q f ρ).unload := by
  let a := Timeline.track z n K₀ N₀ s₀ k₀ Q f ρ
  have e : hopBack^[k₀] z = conclude z := v.complete
  have p := all_layer d q
  have u := space_end x k₀
  have c : n+1 ≤ N₀ := v.fit.cols
  rw [e,show l = a.pos a.stops from d.duration.2] at p
  rw [e] at u
  intro k r j
  have m : addr (conclude z) k < K₀ :=
    (Nat.add_lt_add_left r _).trans_le u
  exact (v.toLayerSound.read_end m ((Nat.succ_lt_succ j.isLt).trans_le c)).trans (p k r j)

section

open Timeline
variable {a₃ : Track F}

theorem not_empty_layer (h : Timeline.LayerFull J a₃) : 0 < a₃.stops := by
  have y := h.finished
  have z := h.entry.positive
  by_contra! l
  rw [Nat.eq_zero_of_le_zero l,Function.iterate_zero_apply] at y
  omega

theorem block_eq_layer (h : Timeline.LayerFull J a₃) (q : Auxiliary a₃.wide (conclude a₃.start) a₃.unload)
    (L : ℕ) :
    block a₃.wide a₃.top a₃.start.1.2.1 L a₃.reportAtEnd =
      endBlock a₃.wide L (conclude a₃.start).1 := by
  let w := conclude a₃.start
  have v : ∃ g, w.1.2.2 = rectangle w.1.2.1 w.1.1.1.1.1.1 g := by
    unfold w
    rw [← h.complete]
    have l := not_empty_layer h
    cases e : a₃.stops with
    | zero => omega
    | succ k => rw [Function.iterate_succ_apply'];exact last_rect _
  have r : w.1.2.1 = a₃.start.1.2.1 := by
    unfold w;rw [← h.complete,count]
  have d : w.1.1.1.1.1 = a₃.start.1.1.1.1.1 := by
    unfold w;rw [← h.complete,dims]
  have k := extract q ((congrArg Prod.fst d).trans h.toLayerSound.axes) v
  change strip _ w.1.1.1.1.1.2 w.1.2.1 _ = w.1.2.2 at k
  rw [r,d] at k
  rw [block,endBlock,Track.reportAtEnd,Track.top]
  unfold w at r
  simp only [k,r]
  rfl

theorem readout_eq_layer (h : Timeline.LayerFull J a₃) (q : Auxiliary a₃.wide (conclude a₃.start) a₃.unload)
    (L : ℕ) :
    readout a₃.wide a₃.top a₃.start.1.2.1 L a₃.reportAtEnd = verdict a₃.start L := by
  rw [readout,block_eq_layer h q,verdict,h.toLayerSound.axes]

end

end Extra

end Uncut

end NR53.Phys

end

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
open Branched.Rescan.Period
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
variable {a₀ : Bunch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Extra
variable {i₄ j₄ k₄ : ℕ} {v₄ : Fin n → F} {f₄ : Grid F}
open Timeline

section
variable {I : Type*} {a₃ : Track F} {A₃ : I → Track F} {x₅ : I → Cabinet F}
  {L₅ n₅ m₅ r₅ K₅ N₅ s₅ : I → ℕ} {T : I → ℝ} {f₅ : I → Grid F}

theorem combined_layer {ρ : Mem ℕ} (J : Issuer F) (x : Padding z.1.1.1.1.1.2 n K₀ N₀ s₀) (y : Stacked R z P)
    (o : Layered n z) (b : Track.LayerEntry n z ρ)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (s : Space z K₀) :
    ∃ k Q, let a := track z n K₀ N₀ s₀ k Q (augment n z f) ρ
           Timeline.LayerFull J a ∧ LayerCompleted A root z a.reportAtEnd ∧
             Auxiliary n (conclude z) a.unload := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨Q,l,k,c,h,a,e⟩ := finite_sequence_layer J (Front.walk y) o 0
  have r := h.transfers.1
  rw [h.duration.2] at r
  have v : Timeline.LayerFull J (track z n K₀ N₀ s₀ k Q (augment n z f) ρ) :=
    ⟨expose_layer h x y o q (retained g),b,a,r,e⟩
  exact ⟨k,Q,v,delivered_layer h x y o b q (retained g) v,presented_layer h (attached z n f) s v⟩

section

variable {t₅ : ℝ}

namespace Fits
variable (j₅ : Fits n m k₄ t₅)
include j₅

end Fits

end

end

section
variable {I : Type*} {a₃ : Track F} {A₃ : I → Track F} {x₅ : I → Cabinet F}
  {L₅ n₅ m₅ r₅ K₅ N₅ s₅ : I → ℕ} {T : I → ℝ} {f₅ : I → RankedGrid F}

theorem fits_layer (v : a₃.LayerSound) (x : Space a₃.start a₃.high) (d : 0 < δ) :
    Fits a₃.wide a₃.top a₃.start.1.2.1 (a₃.bound δ) :=
  ⟨(Nat.cast_le.mpr ((Nat.mul_le_mul x v.fit.cols).trans
    (v.board.trans (a₃.log_one.trans a₃.log_three)))).trans (v.budget_bound d)⟩

theorem paid_end_layer (v : ∀ i, Timeline.LayerFull J (A₃ i))
    (q : ∀ i, Auxiliary (A₃ i).wide (conclude (A₃ i).start) (A₃ i).unload)
    (x : ∀ i, Space (A₃ i).start (A₃ i).high) (d : 0 < δ) (L : I → ℕ) :
    Paid F (fun i => ((A₃ i).launch,(A₃ i).start.1.2.1,L i))
      (fun i => ((A₃ i).reportAtEnd,verdict (A₃ i).start (L i)))
      (fun i => (A₃ i).bound δ) := by
  have p := Paid.input (F:=F) (a:=fun i => ((A₃ i).launch,(A₃ i).start.1.2.1,L i))
    (T:=fun i => (A₃ i).bound δ)
  have y := p.fst.seq (Track.regular_layer d v)
  have s := p.fst.snd.fst.fst.fst.fst.fst.fst.snd
  have m := ((p.fst.fst.snd.fst.pair s).pair p.snd).pair y
  have l (i : I) := fits_layer (v i).toLayerSound (x i) d
  exact y.pair ((m.seq (paid_read l)).congr (fun i => readout_eq_layer (v i) (q i) (L i)))

section

structure LayerRun (J : Issuer F) where
  a : Track F
  f : Grid F
  L : ℕ
  valid : Timeline.LayerFull J a
  size : Space a.start a.high
  input : augment a.wide a.start f = a.grid
  output : Auxiliary a.wide (conclude a.start) a.unload

namespace LayerRun
variable (r : LayerRun J)

def data := test r.a.start r.a.wide r.a.high r.a.cols r.a.window (r.f,r.a.ranking) r.L
def answer := (r.a.reportAtEnd,verdict r.a.start r.L)

theorem paid (J : Issuer F) (d : 0 < δ) :
    Paid F (fun r : LayerRun J => r.data) (fun r => r.answer) (fun r => r.a.bound δ) := by
  have q (r : LayerRun J) := fits_layer r.valid.toLayerSound r.size d
  have a := paid_attach (x₅:=fun r : LayerRun J => r.a.start) (K₅:=fun r => r.a.high)
    (N₅:=fun r => r.a.cols) (s₅:=fun r => r.a.window) (L₅:=fun r => r.L) (f₅:=fun r => (r.f,r.a.ranking)) q
  have b := paid_end_layer (A₃:=fun r : LayerRun J => r.a) (J:=J) (fun r => r.valid)
    (fun r => r.output) (fun r => r.size) d (fun r => r.L)
  exact (a.congr (f:=fun r => (r.a.launch,r.a.start.1.2.1,r.L)) (fun r => by
    simp only [task,r.input];rfl)).seq b

end LayerRun

def LayerSpecificationAt (σ : Cabinet F → ℕ) (δ : ℝ) (p : Code F (Input F) (Result F)) (c : ℕ) : Prop :=
  ∀ {n K N s : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {z : Cabinet F} {f : Grid F} {ρ : Mem ℕ}
    {A C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
    {M : (Fin n → F) →ₗ[F] (Fin n → F)},
    Padding z.1.1.1.1.1.2 n K N s → Stacked R z P → Layered n z → Track.LayerEntry n z ρ →
    Uncut A root (piles n z) (Wedge.home R) D.B C M → Depicts z.1.1.1.1.1.2 C D.c f →
    Space z K → ∀ L : ℕ,
    ∃! r : Result F × ℕ, Returns p (test z n K N s (f,ρ) L) r.1 r.2 ∧
      LayerCompleted A root z r.1.1 ∧ r.1.2 = verdict z L ∧
      (r.2:ℝ) ≤ c * moveTime δ K N s (σ z)

theorem uniform_at_layer (F : Type) [Field F] [DecidableEq F] (d : 0 < δ)
    (σ : Cabinet F → ℕ) (l : ∀ z, steps z ≤ σ z) :
    ∃ (p : Code F (Input F) (Result F)) (c : ℕ), 0 < c ∧ LayerSpecificationAt σ δ p c := by
  obtain ⟨J⟩ := issuer F
  obtain ⟨p,c,h⟩ := LayerRun.paid J d
  refine ⟨p,c+1,Nat.succ_pos _,?_⟩
  intro n K N s U H inst D R P z f ρ A C root M x y o b q g u L
  obtain ⟨k,Q,v,r,w⟩ := combined_layer J x y o b q g u
  have a := h ⟨_,f,L,v,u,rfl,w⟩
  refine ⟨p.run (test z n K N s (f,ρ) L),⟨rfl,?_,?_,?_⟩,fun _ e => Eq.symm e.1⟩
  · exact (congrArg Prod.fst a.1).symm ▸ r
  · exact congrArg Prod.snd a.1
  · have eq : steps z = k := v.measured
    have p : k ≤ σ z := eq ▸ l z
    have m : moveTime δ K N s k ≤ moveTime δ K N s (σ z) := moveTime_mono δ K N s p
    exact a.2.trans (mul_le_mul (Nat.cast_le.mpr (Nat.le_succ _)) m
      (by change 0 ≤ moveTime δ K N s k; unfold moveTime; positivity) (by positivity))

theorem uniform_events_layer (F : Type) [Field F] [DecidableEq F] (d : 0 < δ) :
    ∃ (p : Code F (Input F) (Result F)) (c : ℕ), 0 < c ∧ LayerSpecificationAt steps δ p c := by
  exact uniform_at_layer F d steps (fun _ => le_rfl)

end

def LayerPrepared (n : ℕ) (z : Cabinet F) (f : RankedGrid F) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)), ∃ A root C M,
    Stacked R z P ∧ Layered n z ∧ Track.LayerEntry n z f.2 ∧
      Uncut A root (piles n z) (Wedge.home R) D.B C M ∧ Depicts z.1.1.1.1.1.2 C D.c f.1

theorem paid_verdict_events_layer (d : 0 < δ)
    (h : ∀ i, LayerPrepared (n₅ i) (x₅ i) (f₅ i))
    (o : ∀ i, Padding (x₅ i).1.1.1.1.1.2 (n₅ i) (K₅ i) (N₅ i) (s₅ i))
    (g : ∀ i, Space (x₅ i) (K₅ i)) (L₅ : I → ℕ) :
    Paid F (fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i))
      (fun i => verdict (x₅ i) (L₅ i))
      (fun i => moveTime δ (K₅ i) (N₅ i) (s₅ i) (steps (x₅ i))) := by
  obtain ⟨p,c,_,r⟩ := uniform_events_layer F d
  let X := fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i)
  have e (i) : (p.run (X i)).1.2 = verdict (x₅ i) (L₅ i) ∧
      ((p.run (X i)).2:ℝ) ≤ c * moveTime δ (K₅ i) (N₅ i) (s₅ i) (steps (x₅ i)) := by
    obtain ⟨U,H,inst,D,R,P,A,root,C,M,a,b,q,u,v⟩ := h i
    obtain ⟨w,⟨eq,_,y,k⟩,_⟩ := r (o i) a b q u v (g i) (L₅ i)
    change p.run (X i) = w at eq
    rw [eq]
    exact ⟨y,k⟩
  have a : Paid F X (fun i => (p.run (X i)).1)
      (fun i => moveTime δ (K₅ i) (N₅ i) (s₅ i) (steps (x₅ i))) :=
    ⟨p,c,fun i => ⟨rfl,(e i).2⟩⟩
  exact a.snd.congr fun i => (e i).1

theorem paid_verdict_layer (d : 0 < δ)
    (h : ∀ i, LayerPrepared (n₅ i) (x₅ i) (f₅ i))
    (o : ∀ i, Padding (x₅ i).1.1.1.1.1.2 (n₅ i) (K₅ i) (N₅ i) (s₅ i))
    (g : ∀ i, Space (x₅ i) (K₅ i)) (L₅ : I → ℕ) :
    Paid F (fun i => test (x₅ i) (n₅ i) (K₅ i) (N₅ i) (s₅ i) (f₅ i) (L₅ i))
      (fun i => verdict (x₅ i) (L₅ i))
      (fun i => moveTime δ (K₅ i) (N₅ i) (s₅ i) (leftTime (x₅ i))) := by
  exact (paid_verdict_events_layer d h o g L₅).mono (fun i => moveTime_mono _ _ _ _ (steps_le _))

end

end Extra
end Uncut

end NR53.Phys

end
