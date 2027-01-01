import FastLDMI.Brook.Segment

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}


theorem Segment.cat {k : ℤ}
    (p : Segment M R a D E C P j x L α f l y N f' l₀)
    (r : Segment M R a D E C P j y N (α+l) f' k x₀ B g₀ l₁) :
    Segment M R a D E C P j x L α f (l+k) x₀ B g₀ (l₀++l₁) := by
  obtain ⟨s₀,i₀,z₀⟩ := p.line
  obtain ⟨s₁,i₁,z₁⟩ := r.line
  refine ⟨p.pass.compose r.pass,p.shift.trans r.shift,r.normal,?_,
    ⟨_,i₀.join i₁,?_⟩,?_,.cat p.trail r.trail⟩
  · rw [List.length_append,Int.natCast_add,p.length,r.length]
  · rw [bill_add _ _ _ _ _ _ _ _ y,Int.natCast_add,z₀,z₁]
  rw [apply_join]
  exact p.turn.mul r.turn p.pass.scene.trim

theorem cost_add (M R : ℕ) (C : Finset V) (x y x₀ : Store V K) (l k : ℤ) :
    Meter.cost M (M^2) R C x x₀ (l+k) =
      Meter.cost M (M^2) R C x y l + Meter.cost M (M^2) R C y x₀ k :=
  Meter.work_add .. 

open Hunt.Code in
theorem unit_lower (r : Meter.Shift C x y 1) (M R : ℕ) :
    ((M^2:ℕ):ℤ) + 1 + pairs x.m C + pairs y.m C ≤ Meter.cost M (M^2) R C x y 1 :=
  by
    have d := Meter.work_unit (M^2) R (r.top M zero_le_one)
    exact d

theorem once (z₀ : Scene P C x L) (t₀ : Beam C x.q α f)
    (n₀ : Normal C x) (r₀ : Ready M R a D E C j) (s₀ : v.len ≤ M^2) (h : V) :
    let p := Grove.Code.run v C h P.mate x α f
    let g := p.val
    Segment M R a D E C P j x L α f 1 g.store (Grove.basis C P.mate x g.climb 1 L)
      g.signal [⟨C,h,x,g⟩] ∧
      (p.time:ℤ)+100 ≤ 83000*Meter.cost M (M^2) R C x g.store 1 := by
  obtain ⟨g,q⟩ := Grove.Code.update z₀ t₀ v h
  have r := single z₀ n₀ r₀ g h
  exact ⟨r,by have := unit_lower r.shift M R;omega⟩


end
end FastLDMI.Brook
