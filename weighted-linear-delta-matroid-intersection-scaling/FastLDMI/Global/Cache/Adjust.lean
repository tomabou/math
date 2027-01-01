import FastLDMI.Global.Cache.Lookup

/-! # Applying a revision to the live matrix and charged directory -/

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


open Pulse
variable {D : Finset (Axes T I)}
    {displace : Chip T I n → Finset (Axes T I) → Shift (Axes T I) (Aux T I n) K}

def adjust (r : Rig T I K n) (Y : Store (Axes T I) K)
    (mark : Pulse (Finset (Axes T I))) (displace : Chip T I n → Finset (Axes T I) → Shift (Axes T I) (Aux T I n) K)
    (G : Cargo T I K) := do
  let z ← take n G
  Pulse.cases z (fun _ => ref none) fun x => do
    let t ← Summit.pairs r.axes
    let D ← mark
    let a ← r.execute fun q => revise q r.solver Y t t D (displace q D) x
    save a

theorem adjusted {mark : Pulse (Finset (Axes T I))}
    (r : Rig T I K n) (Y : Store (Axes T I) K)
    (x : Dock T I K n) (h : mark.Ensures (· = D) (4+r.axes.len*13))
    (f : Chip T I n → Finset (Axes T I) → Shift (Axes T I) (Aux T I n) K) :
    let a := revise r.device r.solver Y mate mate D (f r.device D) x
    let b := r.adjust Y mark f (stored x)
    b.val = stored a.val ∧ b.time ≤ 50 + r.plan.time + 24*r.axes.len + a.time := by
  obtain ⟨e,u⟩ := Summit.pairs_ok r.axes
  have j := r.run (fun q => revise q r.solver Y mate mate D (f q D) x)
  have t := (take_ok x).2
  have w := h.2
  simp only [adjust,bind_val,bind_time,(take_ok x).1,Pulse.cases,e,h.1,j.1,j.2]
  rw [(save_ok _).1]
  refine ⟨rfl,?_⟩
  have := (save_ok (revise r.device r.solver Y mate mate D (f r.device D) x).val).2
  omega

def sameBase (n : ℕ) (M : ℕ) : Pulse ℕ :=
  match n with
  | 0 => ref M
  | j+1 => do
    let v ← sameBase j M
    Pulse.plus v v

theorem sameBase_ok (n M : ℕ) : (sameBase n M).Ensures (· = 2^n*M) (1+5*n) := by
  induction n with
  | zero => simp [sameBase,Ensures]
  | succ n ih =>
    simp only [sameBase,Ensures,bind_val,bind_time,ih.1,Pulse.plus,pow_succ]
    exact ⟨by ring,by have := ih.2;omega⟩

def large (r : Rig T I K n) (l : Finset T) := do
  let count ← sumOn r.terms l (fun _ => ref 1)
  let cutoff ← sameBase 7 r.M
  Pulse.lt cutoff count

theorem large_ok (r : Rig T I K n) (l : Finset T) :
    ((large r l).val ↔ 128*r.M < l.card) ∧ (large r l).time ≤ 44 + 17*r.terms.len := by
  have h := sameBase_ok 7 r.M
  have t := sumOn_le r.terms l (f:=fun _ => ref 1) (n:=1) (fun _ => le_rfl)
  constructor
  · simp [large,h.1,Pulse.lt,sumOn_val]
  simp only [large,bind_time,Pulse.lt]
  have := h.2
  omega

end Rig

end
end FastLDMI.Global.Cache
