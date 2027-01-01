import FastLDMI.Leap.Origin

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {D : Store V K} {g : V → K} {X Y : Matrix V V K}

structure Valid (e : U → V) (C : Finset V) (P Q : Input V K) (D : Store V K)
    (h : V) (q : V → ℤ) (g : V → K) (L : Matrix V V K)
    (x : Store V K) (X : Matrix V V K) (f : V → K) (l : ℤ) (r : Report V K) : Prop where
  witness : ∃ Y, Trace Q C h x X (D.q h) f l r Y ∧
    Repaired e (inside C) P Q (crown h q l g D) r.store L Y
  count : (r.log.length:ℤ) ≤ 2*increase P Q e + 2
  duration : (r.log.length:ℤ) ≤ l
  shift : Meter.Shift C x r.store l

open Hunt.Code
/-- Correctness and both charging rules for one old branch.
    The number of actual scan or jump calls is independent of the
    magnitude of the old integer length. -/
theorem repair [DecidableEq K] (v : Axis V)
    (z : Origin e C P Q D h g M x X f)
    (y : Branch P (inside C) h q L l g D.toBed M) :
    let t := Code.run v C h Q.mate l x (D.q h) f
    Valid e C P Q D h q g L x X f l t.val ∧
    (t.time:ℤ) ≤ 19+520000*((v.len:ℤ)+1)^2*(increase P Q e+1) ∧
    ∀ A B, (t.time:ℤ) ≤ 19+260000*
      (((v.len:ℤ)+1)*l + 2*Meter.released A v.len B C x t.val.store l +
        pairs x.m C - pairs t.val.store.m C) := by
  intro t
  have j := z.gate y
  obtain ⟨⟨N,w⟩,a,b⟩ := Code.paid v j z.scene (z.beam y) y.positive.le
  have e₀ : (t.val.log.length:ℤ) ≤ 2*increase P Q e + 2 := by
    have q := w.cycles j (z.start y)
    simpa only [zero_add] using q
  have u : (t.val.log.length:ℤ) ≤ l := w.span.1
  refine ⟨⟨⟨N,w,z.finish y w⟩,e₀,u,w.span.2⟩,?_,?_⟩
  · exact a.trans (by
      have g := mul_le_mul_of_nonneg_left e₀ (sq_nonneg ((v.len:ℤ)+1))
      change 19 + 260000*((v.len:ℤ)+1)^2*t.val.log.length ≤ _
      linarith)
  intro A B
  have b₀ : (t.time:ℤ) ≤ 19+260000*Code.allowance A v.len B C x l t.val := b A B
  unfold Code.allowance at b₀
  have := mul_le_mul_of_nonneg_left u (by positivity : (0:ℤ) ≤ (v.len:ℤ)+1)
  omega


end
end FastLDMI.Leap
