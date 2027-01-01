import FastLDMI.Blocking.Pipe.Scalar.ReplayTrace

/-! The ascending pass processes only its designated jobs. An unrelated vertex keeps its old row throughout the pass. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

structure Transcript (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (L D : Finset (Fin n)) (x : Pulse n) (S : Finset (Fin n)) (y : Pulse n) : Prop where
  faithful : Faithful A R χ y
  shift : Shift A R χ x y
  fresh : ∀ i, (i ∉ S ∨ i ∉ L) → Same x y i
  seen : ∀ i ∈ S, i ∈ L → Trace A D x.pos y i

theorem Transcript.update (v : Transcript A R χ L D x₀ S x₁)
    (a : ∀ i ∈ S, i < u) (l : L ⊆ x₀.ask) (t : Agrees D θ χ)
    (d : u ∈ L) (b : Spoken A D θ x₁ x₂ u) :
    Transcript A R χ L D x₀ (insert u S) x₂ := by
  have z := v.fresh u (Or.inl (fun e => lt_irrefl _ (a u e)))
  have h := z.2.1.mp (l d)
  have g := b.shift v.faithful t h
  refine ⟨b.preserves v.faithful t h,v.shift.trans g,?_,?_⟩
  · intro i y
    have k : i ≠ u := by
      rintro rfl
      exact y.elim (fun e => e (mem_insert_self ..)) (fun e => e d)
    have j : i ∉ S ∨ i ∉ L :=
      y.imp (fun e h => e (mem_insert_of_mem h)) id
    exact (v.fresh i j).trans (b.away i k)
  intro i y q
  rcases mem_insert.mp y with rfl|e
  · exact b.trace v.faithful t h z.2.2.1
  exact (v.seen i e q).retain v.faithful.bounded g.live
    (fun j w => b.away j (lt_of_le_of_lt w (a i e)).ne)

theorem Transcript.next (v : Transcript A R χ L D x₀ S x₁)
    (a : ∀ i ∈ S, i < u) (l : L ⊆ x₀.ask) (t : Agrees D θ χ) :
    Transcript A R χ L D x₀ (insert u S) (ballot A L D θ u x₁).value := by
  by_cases d : u ∈ L
  · exact v.update a l t d (ballot_yes v.faithful.bounded d)
  simp only [ballot,if_neg d]
  refine ⟨v.faithful,v.shift,?_,?_⟩
  · exact fun i e => v.fresh i (e.imp (fun w h => w (mem_insert_of_mem h)) id)
  intro i y q
  rcases mem_insert.mp y with rfl|e
  · exact (d q).elim
  exact v.seen i e q

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
