import FastLDMI.Brook.Record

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


def bill (M R a : ℕ) (D C : Finset V) (μ : V → V) (j : V) (x y : Store V K)
    (l : ℤ) : ℤ := ((M^2:ℕ):ℤ)*l + dues M R a D C μ j x y l

theorem bill_zero (M R a : ℕ) (D C : Finset V) (μ : V → V) (j : V) (x : Store V K) :
    bill M R a D C μ j x x 0 = 0 := by
  simp [bill,dues,Stash.terms,surplus,Meter.released,Meter.credit_refl,splitFee,Armed.dist]

theorem bill_add (M R a : ℕ) (D C : Finset V) (μ : V → V) (j : V) (x y x₀ : Store V K)
    (l d : ℤ) :
    bill M R a D C μ j x x₀ (l+d) =
      bill M R a D C μ j x y l + bill M R a D C μ j y x₀ d := by
  unfold bill
  rw [mul_add,dues_add M R a D C μ j x y]
  omega

structure Segment (M R a : ℕ) (D E C : Finset V) (P : Input V K) (j : V)
    (x : Store V K) (L : Matrix V V K) (α : ℤ) (f : V → K) (l : ℤ)
    (y : Store V K) (N : Matrix V V K) (f' : V → K) (l₀ : List (Current.Entry V K)) : Prop where
  pass : Pass P C x L α f l y N f'
  shift : Meter.Shift C x y l
  normal : Normal C y
  length : (l₀.length:ℤ) = l
  line : ∃ z, Line true M a D E C x C y l₀ z ∧ (z : ℤ) = bill M R a D C P.mate j x y l
  turn : Rotates C L N (applyAll l₀)
  trail : Trail P C x y l

theorem refl (z₀ : Scene P C x L) (t₀ : Beam C x.q α f) (n₀ : Normal C x) :
    Segment M R a D E C P j x L α f 0 x L f [] :=
  ⟨Pass.start z₀ t₀,Meter.Shift.refl _ _,n₀,rfl,⟨0,Line.refl ..,(bill_zero ..).symm⟩,
    no_turn z₀.trim,.nil⟩

theorem single (z₀ : Scene P C x L) (n₀ : Normal C x)
    (r₀ : Ready M R a D E C j) (k₀ : Grove.Code.Done P C x L α f g) (h : V) :
    Segment M R a D E C P j x L α f 1 g.store (Grove.basis C P.mate x g.climb 1 L)
      g.signal [⟨C,h,x,g⟩] := by
  have n := normal_tick z₀ n₀ k₀
  refine ⟨k₀.pass,?_,n,rfl,?_,by rw [apply_one];exact tick z₀ k₀,.unit z₀ k₀⟩
  · rw [k₀.eqn]
    exact (Meter.shift_clean z₀ k₀.found).mono (subset_univ _)
  obtain ⟨s,c,e,y,b,w,q⟩ := r₀
  have f₀ := k₀.pass.scene.trim
  rw [k₀.eqn] at f₀ n ⊢
  obtain ⟨i,p⟩ := Current.marked z₀ k₀.found c e y b w s q f₀ n
  refine ⟨_,Line.one (e:=⟨C,h,x,Grove.Code.outcome C P.mate x g.climb 1 f⟩) i,?_⟩
  unfold bill;rw [mul_one,Int.natCast_add,Int.toNat_of_nonneg p];rfl


end
end FastLDMI.Brook
