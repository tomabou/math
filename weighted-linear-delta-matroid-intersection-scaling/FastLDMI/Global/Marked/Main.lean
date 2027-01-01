import FastLDMI.Global.Marked.Ratings

/-! # Global synthesis from the remaining physical services -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

variable {w : Positive} {s : Finder} {v : LowerFamily} {ε : ℝ}

theorem upper_valid (a : w.Valid) (b : s.Valid w) : UpperFamily.Valid (upper w s) := by
  intro ε q
  obtain ⟨f,g,r,z,l⟩ := a q
  obtain ⟨u,j₁,t,j₂,d⟩ := b q
  refine ⟨fun N => price (rate q f u N),fun n => g n+j₁ n,((rated q r t).factor 6).factor 1024,z.together j₂,?_⟩
  intro K _ _ m i N n data h
  obtain ⟨j,p,o⟩ := l K m i N n data h
  obtain ⟨k,q₀,y⟩ := d K m i N n data h
  have c := funded q h (f:=f) (r:=u) p q₀ o y
  refine ⟨_,le_of_eq ?_,c.serves q.valid h.size (rebuild q f u)⟩
  unfold price
  ring

theorem solve (a : w.Valid) (b : s.Valid w) (d : v.Valid) (p : 0 < ε) :
    ∃ (D : ℕ) (h : 0 < D) (g : MM.Kernels),
      (Program.mk D h g (equip (upper w s) v g)).Optimizes ε :=
  Global.solve (upper_valid a b) d p

end
end FastLDMI.Global.Marked
