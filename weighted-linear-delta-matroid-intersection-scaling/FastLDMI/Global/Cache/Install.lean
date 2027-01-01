import FastLDMI.Global.Cache.Rig

/-! # Initializing both matrix orientations and paying the initial reserve -/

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


open Pulse Passage

def overhead (r : Rig T I K n) :=
  r.plan.time + 250 + 50*r.axes.len + 25*r.terms.len

def initialCost (r : Rig T I K n) :=
  r.overhead + issue r.device r.β r.R (r.height+r.M) +
    unitRate r.device r.β r.R * credit r.device (r.height+r.M)

def install (r : Rig T I K n) (X : Store (Axes T I) K) (A : Mat (Axes T I) K) := do
  let m ← Summit.pairs r.axes
  let B ← ref (Matrix.of A)
  let x ← r.execute fun q => start q r.solver X m B
  save x

theorem installed (r : Rig T I K n) (F : Chart T I K) (X : Store (Axes T I) K) :
    let y := start r.device r.solver X (plant F).mate (plant F).mat
    let z := r.install X F.mat
    z.val = stored y.val ∧ z.time ≤ r.overhead + y.time := by
  obtain ⟨e,u⟩ := Summit.pairs_ok r.axes
  have a := r.run (fun q => start q r.solver X (plant F).mate (plant F).mat)
  dsimp only
  unfold install
  have v : mate = (plant F).mate := rfl
  have j : Matrix.of F.mat = (plant F).mat := rfl
  simp only [bind_val,bind_time,e,v,j,ref_val,ref_time,a.1,a.2,overhead]
  rw [(save_ok _).1]
  exact ⟨rfl,by have := (save_ok (start r.device r.solver X (plant F).mate (plant F).mat).val).2
                omega⟩

theorem install_ok (g : r.Verified)
    (v : Marked.Prepared r.M (largeLimit r.N) F X L)
    (strict : ∀ e, F.tight ∅ e → e = ∅) :
    let p := r.install X F.mat
    r.resident F X p.val ∧ p.time + r.balance p.val ≤ r.initialCost := by
  have x := start_paid g (r.scene v strict)
  have y := r.installed F X
  dsimp only
  rw [y.1,balance_stored]
  refine ⟨⟨_,rfl,x.1⟩,?_⟩
  unfold value initialCost
  have a := y.2
  have b := x.2
  omega

end Rig

end
end FastLDMI.Global.Cache
