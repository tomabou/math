import FastLDMI.Global.Cache.Refresh

/-! # Paying for a simultaneous chart exchange and restoring the persistent cache -/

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


open Finder.Path

def next (r : Rig T I K n) (Y : Store (Axes T I) K) (t : Finset T) (d : Finset I)
    (G : Cargo T I K) :=
  r.adjust Y (Forward.selectedAxes r.axes t d)
    (fun q D => Cache.replace q r.mm D) G

def turn (r : Rig T I K n) (D : Finset (Axes T I)) :=
  Cache.replace (K:=K) r.device r.mm D

def levy (r : Rig T I K n) := rider r.device r.β r.R r.a
def tax (r : Rig T I K n) := toll r.device r.β r.R r.a r.M
def potential (r : Rig T I K n) (X : Store (Axes T I) K) :=
  charge r.M (largeLimit r.N) r.levy X

theorem turned (r : Rig T I K n) (Y : Store (Axes T I) K)
    (x : Dock T I K n) (t : Finset T) (d : Finset I) :
    let z := revise r.device r.solver Y mate mate (FastLDMI.axes t d) (r.turn (FastLDMI.axes t d)) x
    let y := r.next Y t d (stored x)
    y.val = stored z.val ∧ y.time ≤ r.overhead + z.time := by
  have h := adjusted r Y x
    ⟨Forward.selected_val r.axes t d,Forward.selected_time r.axes t d⟩
    (fun q D => Cache.replace q r.mm D)
  unfold next turn
  exact ⟨h.1,h.2.trans (Nat.add_le_add_right (by unfold overhead; omega) _)⟩

theorem next_ok (g : r.Verified)
    (v : Marked.Prepared r.M (largeLimit r.N) F X L)
    (w : Marked.Prepared r.M (largeLimit r.N) Q Y J)
    (strict : ∀ e, F.tight ∅ e → e = ∅) (strict' : ∀ e, Q.tight ∅ e → e = ∅)
    (i : r.resident F X G) (tight : F.tight t d)
    (b : Transfer r.M (largeLimit r.N) (FastLDMI.axes t d) X Y)
    (c : CorrectShift r.device (plant F) (plant Q) (FastLDMI.axes t d) (r.turn (FastLDMI.axes t d)) j) :
    let y := r.next Y t d G
    r.resident Q Y y.val ∧
      y.time + (r.potential Y + r.balance y.val) ≤ r.potential X + r.balance G +
        (r.movement + j + r.tax * (t.card+2*d.card)) := by
  obtain ⟨x,rfl,o⟩ := i
  have old := r.scene v strict
  have s := r.scene w strict'
  have p : Payout.Source r.device.c (plant F) :=
    ⟨g.ok.basis,old.good.1,old.good.2.1⟩
  have a : Sufficient r.device (plant F) X (FastLDMI.axes t d) :=
    fun _ _ m => Payout.Covers.pivot p old.view v.matched m tight
  obtain ⟨e,keep,h,u⟩ := revise_ok g old s o a c
  have y := r.turned Y x t d
  dsimp only
  rw [y.1,balance_stored,balance_stored]
  refine ⟨⟨_,rfl,e⟩,?_⟩
  have z := pivot_bill old s h b r.device r.a r.β r.R j r.correctSize
  rw [show (FastLDMI.axes t d).card = t.card+2*d.card from by simp [FastLDMI.axes,two_mul]] at z
  have h₀ := y.2
  unfold movement tax value potential charge levy
  simp only [plant] at u
  simp only [Meter.value] at z
  omega

end Rig

end
end FastLDMI.Global.Cache
