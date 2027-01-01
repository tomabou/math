import FastLDMI.Small.History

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

variable [DecidableEq K]

def jump (v : Axis V) (C : Finset V) (x : Store V K) (S : V → Answer V K)
    (h : V) (m : V → V) (l : ℤ) (f : V → K) :=
  Leap.Code.run v C h m l (start C x S) (x.q h) (trial C x.m S f)

theorem Children.jump (w : Children r P Q C x M S Z) (v : Axis V)
    (z : Branch P (inside C) h q L l f x.toBed M)
    (g : extra P Q C ≤ B) :
    let o := Small.jump v C x S h Q.mate l f
    (∃ N, Leap.Trace Q C h (start C x S) (diagonal C (blockMap x.m Z))
      (x.q h) (trial C x.m S f) l o.val N) ∧
    o.val.log.length ≤ 2*(B+1) ∧ o.time ≤ 19+260000*extent v C*o.val.log.length := by
  classical
  let a := Span.subtype (inside C)
  have d := w.entrance a z.ordinary h f
  obtain ⟨t,_⟩ := Leap.repair v d z
  obtain ⟨N,b,_⟩ := t.witness
  refine ⟨⟨N,b⟩,?_,cost_run v d.scene (d.beam z) z.center l⟩
  have c := t.count
  rw [increase_eq _ _ a] at c
  unfold Small.jump
  omega

theorem finish (v : Axis V)
    (s : Scope r B P Q C D h q L (.fork l f x.toBed x.nodes))
    (y : Branch P (inside C) h q L l f x.toBed M)
    (p : ∀ i, inside C i → Real P (region (inside C) x.m (x.m i))
      (x.m i) x.q M (x.nodes (x.m i)))
    (u : ∃ i ∈ C, i ∈ D)
    (b : ∀ i ∈ sons C x.m, Correct r B P Q (part C x.m i) D i x.q M (x.nodes i) (S i)) :
    let o := jump v C x S h Q.mate l f
    Correct r B P Q C D h q L (.fork l f x.toBed x.nodes) (complete C x S h f o.val) ∧
    o.val.log.length ≤ 2*(B+1) ∧ o.time ≤ 19+260000*extent v C*o.val.log.length := by
  classical
  have k (i : V) : ∃ Z, i ∈ sons C x.m →
      Solved r P Q (part C x.m i) i x.q M (x.nodes i) (S i) Z ∧
      History r B P Q D (part C x.m i) i x.q M (x.nodes i) (S i) Z := by
    by_cases g : i ∈ sons C x.m
    · obtain ⟨Z,t⟩ := b i g
      exact ⟨Z,fun _ => t⟩
    exact ⟨0,fun a => (g a).elim⟩
  choose Z hz using k
  have w : Children r P Q C x M S Z := ⟨⟨y.low,p⟩,s.raise,fun i q => (hz i q).1⟩
  obtain ⟨⟨N,t⟩,c,d⟩ := w.jump v y s.limit
  exact ⟨⟨N,w.solved y t,.fork u y w (fun i g => (hz i g).2) t c⟩,c,d⟩


end
end FastLDMI.Small
