import NR15.Root.TiltSheet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


open NR15.Root.Flag
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {D X : Finset I}
    {f p q r : I → F} {L M N : Flag.Sequence I F} {v : Flag.Note I F}
    {W : ℕ → I → F}


/-- One transit location chosen from a first-kind group. -/
structure Brand (R V : Finset ℕ) (A : Columns F) (a b : Col F) (j : ℕ)
    (W : ℕ → I → F) (K : Matrix I I F) (owner : I → I) (ρ : I → ℕ)
    (D : Finset I) (f : I → F) (L : Flag.Sequence I F) (v : Flag.Note I F) : Prop where
  lead : Above R V A a b j W L
  here : ∀ i ∈ R, col W v.1 i = A j i
  order : ∃ N, Normal K owner D f ρ (L ++ v :: N)
  shows : ∃ g : I → F, Lost g L ∧ g ⬝ᵥ v.1 ≠ 0

theorem brand (w : Best R (Pair V A a b) P) (g : V ⊆ R) (e : j ∈ P ∩ V)
    (h : Above R V A a b j W L) (z : ∀ i ∈ R, col W v.1 i = A j i)
    (n : Normal K owner D f ρ (L ++ v :: N)) :
    Brand R V A a b j W K owner ρ D f L v := by
  obtain ⟨x,p⟩ := crux w g e
  exact ⟨h,z,⟨N,n⟩,probe W P x,h.lost w.sub p.blocked,(probe_eq z w.sub x).trans_ne p.current⟩

namespace Brand
variable (d : Brand R V A a b j W K owner ρ D f L v)
include d

theorem actual : ∃ p, Realizes K owner D f v.2 p := by
  obtain ⟨g,u,n⟩ := d.shows
  obtain ⟨N,w⟩ := d.order
  obtain ⟨p,h,_⟩ := Flag.Ordered.found w _ _ _ rfl g u n
  exact ⟨p,h⟩

theorem leading (h : Lost q L) (e : Weak owner ρ v.2 X)
    (t : Won (Realizes K owner D f) q X) : X = v.2 ∧ q ⬝ᵥ v.1 ≠ 0 := by
  obtain ⟨g,u,n⟩ := d.shows
  obtain ⟨N,w⟩ := d.order
  exact Flag.Ordered.stable w (P:=L) (v:=v) (B:=N) rfl u n
    (fun _ _ _ p q => p.2.gen _ q.2.rad q.2.orth) h e t

theorem test (h : Lost q L) (w : Realizes K owner D f v.2 p) :
    q ⬝ᵥ p ≠ 0 ↔ q ⬝ᵥ v.1 ≠ 0 := by
  refine ⟨fun t => (d.leading h (Weak.refl _ _ _) ⟨_,w,t⟩).2,?_⟩
  obtain ⟨N,m⟩ := d.order
  intro z
  obtain ⟨p',h',l⟩ := Flag.Ordered.found m _ _ _ rfl q h z
  exact w.2.test.mp (h'.2.test.mpr l)

end Brand

end NR15.Root.Tilt
