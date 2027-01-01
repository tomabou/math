module

public import Delta.Prepare

/-! A trial over the input field, including simulation of all roots.
Index zero is fixed in the proof before the random tape is drawn. -/
@[expose] public section

namespace Delta
open Matrix Finset View SplitField
noncomputable section

variable {W F K : Type*} [Field F] [Field K] {E : Type} [Fintype E] [DecidableEq E]
    {l Q D : ℕ} {r : Rate} {Γ : View W F} {I : W → Input E F} {q : Board E}

structure Given (Γ : View W F) (I : W → Input E F) (q : Board E) : Prop where
  same : ∀ w, Γ.live w → (I w).board = q
  left : Γ.Mat fun w => (I w).A
  right : Γ.Mat fun w => (I w).B

omit [Fintype E] [DecidableEq E] in
theorem Given.mono {Δ : View W F} (h : Given Γ I q) (d : Γ ≤ Δ) : Given Δ I q :=
  ⟨fun w hw => h.same w (d.1 w hw),h.left.mono d,h.right.mono d⟩

abbrev Reply (E : Type*) := Option (Finset E)

def SampleOK (I : Input E F) (a : Alphabet F K l Q) (j : Fin l) (x : E → Fin Q)
    (o : List (Reply E)) :=
  o.length ≤ l ∧ (∀ y ∈ o, I.Sound y) ∧
  ∃ y ∈ o, (I.map a.chart.f).TrialOK (a.value j ∘ x) y

def coded (r : Rate) (l D n : ℕ) := runCost l (trialBound r D n) l

theorem sample {a : Alphabet F K l Q} (j : Fin l) (x : E → Fin Q)
    (m : Square F r) (g : Given Γ I q) (s : a.Ready Γ)
    (hn : 0 < Fintype.card E) (hl : 40*Fintype.card E ≤ r.limit) (hd : 32*q.size ≤ D) :
    Plan raw Γ (coded r l D (Fintype.card E)) fun Δ =>
      ∃ o : List (Reply E), ∀ w, Δ.live w → SampleOK (I w) a j x o := by
  let v := a.chart
  let U := fun z : W × Fin l => (I z.1).map v.f
  let α := fun z : W × Fin l => a.value z.2 ∘ x
  let S := fun _ : W => (univ : Finset (Fin l))
  let Λ : View (W × Fin l) K := ⟨fun z => Γ.live z.1,Access v Γ S⟩
  have h : Loaded Λ U α q := by
    refine ⟨fun z hz => g.same z.1 hz,?_,?_,?_⟩
    · exact fun i k => Λ.read (constant v _ (g.left i k))
    · exact fun i k => Λ.read (constant v _ (g.right i k))
    · exact fun i => Λ.read (s (x i))
  have st : Tracks v Λ Γ S := tracks_of (fun _ hw _ _ => hw) (fun _ z => z)
  have z := simulate (fixed_trial h hn hl hd) m
    (fun p o => (U p).TrialOK (α p) o) (fun _ h => h) st
  refine z.post ?_
  rintro Δ _ ⟨o,ho,p⟩
  refine ⟨o,fun w hw => ⟨ho,?_,(p w hw).2 j (mem_univ _)⟩⟩
  intro y hy
  obtain ⟨i,_,u⟩ := (p w hw).1 y hy
  exact ((I w).sound_map v.f y).mp u.sound

end
end Delta
