import FastLDMI.Small.Cost

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}

variable {o : Leap.Report V K}

def complete (C : Finset V) (x : Store V K) (S : V → Answer V K) (h : V)
    (f : V → K) (o : Leap.Report V K) : Answer V K :=
  ⟨o.store,series C (initial C x.m S h f) o.log,
    .patch (fun i => (S i).story) (start C x S) o.log⟩

/-- The subproblems, exactly in the old tree, and the actual local
rotations in each positive repair. The extra matrices are ghost data. -/
inductive History (r B : ℕ) (P Q : Input V K) (D : Finset V) :
    Finset V → V → (V → ℤ) → Matrix V V K → Twig V K → Answer V K → Matrix V V K → Prop
  | idle {C h q L t} (untouched : ∀ i ∈ C, i ∉ D) :
      History r B P Q D C h q L t (rest C h q t) L
  | leaf {C h q L R J} (ok : Pair P (inside C) h q L R J) :
      History r B P Q D C h q L (.pair R J) (rest C h (raised q P.pay Q.pay) (.pair R J)) L
  | fork {C h q L M l f x S Z o N}
      (seen : ∃ i ∈ C, i ∈ D)
      (old : Branch P (inside C) h q L l f x.toBed M)
      (family : Children r P Q C x M S Z)
      (kids : ∀ i ∈ sons C x.m, History r B P Q D (part C x.m i) i x.q M
        (x.nodes i) (S i) (Z i))
      (walk : Leap.Trace Q C h (start C x S) (diagonal C (blockMap x.m Z))
        (x.q h) (trial C x.m S f) l o N)
      (count : o.log.length ≤ 2*(B+1)) :
      History r B P Q D C h q L (.fork l f x.toBed x.nodes) (complete C x S h f o) N

def Correct (r B : ℕ) (P Q : Input V K) (C D : Finset V) (h : V) (q : V → ℤ)
    (L : Matrix V V K) (t : Twig V K) (w : Answer V K) :=
  ∃ M, Solved r P Q C h q L t w M ∧ History r B P Q D C h q L t w M

theorem Children.solved (w : Children r P Q C x M S Z)
    (z : Branch P (inside C) h q L l f x.toBed M)
    (g : Leap.Trace Q C h (start C x S) (diagonal C (blockMap x.m Z))
      (x.q h) (trial C x.m S f) l o N) :
    Solved r P Q C h q L (.fork l f x.toBed x.nodes) (complete C x S h f o) N := by
  classical
  have a := w.entrance (Span.subtype (inside C)) z.ordinary h f
  refine ⟨g.pass.scene.trim,Small.normal g a.scene w.clip_start,?_,?_⟩
  · intro U _ _ e s
    exact ((w.entrance s z.ordinary h f).finish z g).above
  intro U _ _ e s
  change (series C (initial C x.m S h f) o.log).submatrix e e = _
  rw [series_eq g s,w.initial_sub s z,bridge_comp (a.scene.trim.unit s)]


end
end FastLDMI.Small
