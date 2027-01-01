import FastLDMI.Global.Cache.Adjust

/-! # Dual movements including the empty directory and the live threshold -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}


namespace Rig
variable {r : Rig T I K n} {x : Dock T I K n}


open Pulse Finder.Path

def update (r : Rig T I K n) (l : Finset T) (Y : Store (Axes T I) K)
    (G : Cargo T I K) := do
  let z ← large r l
  Pulse.test z
    (fun _ => r.adjust Y (Pulse.mask r.axes fun _ => ref false) (fun _ _ => ref) G)
    (fun _ => ref G)

theorem idle (r : Rig T I K n) (l : Finset T) (Y : Store (Axes T I) K) :
    (r.update l Y none).Ensures (· = none) r.overhead := by
  have b := (r.large_ok l).2
  simp only [Ensures,update,bind_val,bind_time,test_val,test_time,adjust,take,
    Pulse.cases,ref_val,ref_time,ite_self,overhead]
  constructor
  · trivial
  split <;> omega

theorem observe (r : Rig T I K n) (l : Finset T) (Y : Store (Axes T I) K)
    (x : Dock T I K n) (z : 128*r.M < l.card) :
    let a := revise r.device r.solver Y mate mate ∅ ref x
    let u := r.update l Y (stored x)
    u.val = stored a.val ∧ u.time ≤ r.overhead + a.time := by
  have m : (Pulse.mask r.axes fun _ => ref false).Ensures (· = ∅) (4+r.axes.len*13) := by
    refine ⟨by ext;simp [mask_val],?_⟩
    apply (mask_le r.axes (n:=1) (fun _ => le_rfl)).trans
    omega
  have b := adjusted r Y x m (fun _ _ => ref)
  have g := r.large_ok l
  simp only [update,bind_val,bind_time,test_val,test_time,g.1.mpr z,if_true]
  refine ⟨b.1,?_⟩
  have := b.2
  have := g.2
  unfold overhead
  omega

def movement (r : Rig T I K n) :=
  r.overhead + daily r.device r.β r.R (r.height+r.M) + 1

theorem update_ok (g : r.Verified) (mat : F.mat = Q.mat)
    (strict : ∀ e, F.tight ∅ e → e = ∅) (strict' : ∀ e, Q.tight ∅ e → e = ∅)
    (prior : 128*r.M < F.live.card →
      Marked.Prepared r.M (largeLimit r.N) F X L ∧
      Marked.Prepared r.M (largeLimit r.N+2) Q Y J ∧ r.resident F X G)
    (loss : ∀ i, Loss 4 (path univ X i) (path univ Y i)) :
    let p := r.update F.live Y G
    (128*r.M < F.live.card → r.resident Q Y p.val) ∧
      p.time + r.balance p.val ≤ r.balance G + r.movement := by
  by_cases a : 128*r.M < F.live.card
  · obtain ⟨v,w,x,rfl,t⟩ := prior a
    have s := r.scene v strict
    have u : Scene (plant Q) Y J r.M r.height := Rig.prior w strict' le_rfl
    have h := r.observe F.live Y x a
    obtain ⟨z,keep,e,k⟩ := revise_ok g s u t
      (fun _ _ _ => Payout.Covers.none _ _ _ _ _) (shift_none r.device (by rw [plant,plant,mat]))
    have b := light_bill s u e loss r.device r.β r.R 1
    dsimp only
    rw [h.1,balance_stored,balance_stored]
    refine ⟨fun _ => ⟨_,rfl,z⟩,?_⟩
    have := h.2
    simp only [plant] at k
    unfold movement value
    omega
  have b := r.large_ok F.live
  have eq : (large r F.live).val = false := Bool.eq_false_iff.mpr (mt b.1.mp a)
  simp only [update,bind_time,bind_val,test_val,test_time,eq,Bool.false_eq_true,if_false,
    ref_val,ref_time,movement,overhead]
  exact ⟨fun h => (a h).elim,by have := b.2;omega⟩

end Rig

end
end FastLDMI.Global.Cache
