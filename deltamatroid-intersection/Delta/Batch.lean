module

public import Delta.Best

/-! All trials share a prepared alphabet. The actual arithmetic program
is extracted once for each discrete control branch and works for every
pair of input matrices reaching that branch. -/
@[expose] public section

namespace Delta
open Matrix View SplitField
noncomputable section

abbrev Cells (E : Type*) := Bool × E × E
abbrev Assign (E : Type*) (Q u : ℕ) := Fin u → E → Fin Q
abbrev Arithmetic (E : Type*) := Code (Cells E) (List (Reply E))

variable {E : Type} [Fintype E] [DecidableEq E] {W F K : Type*} [Field F] [Field K]
    {Γ : View W F} {I : W → Input E F} {q : Board E} {r : Rate}
    {l Q u D t : ℕ} {a : Alphabet F K l Q}

def Input.data (I : Input E F) (c : Cells E) :=
  if c.1 then I.A c.2.1 c.2.2 else I.B c.2.1 c.2.2

def BatchOK (I : Input E F) (a : Alphabet F K l Q) (j : Fin l)
    (x : Assign E Q u) (o : List (Reply E)) :=
  o.length ≤ u*l ∧ (∀ y ∈ o, I.Sound y) ∧ ∀ i : Fin u,
    ∃ y ∈ o, (I.map a.chart.f).TrialOK (a.value j ∘ x i) y

theorem batching {j : Fin l} {x : Assign E Q u} {o : Fin u → List (Reply E)}
    {I : Input E F} (h : ∀ i, SampleOK I a j (x i) (o i)) :
    BatchOK I a j x (List.ofFn o).flatten := by
  refine ⟨?_,?_,?_⟩
  · rw [List.length_flatten]
    have hh := List.sum_le_length_nsmul ((List.ofFn o).map List.length) l (by
      intro c hc
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact (h i).1)
    simpa using hh
  · intro y hy
    obtain ⟨s,hs,e⟩ := List.mem_flatten.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (h i).2.1 _ e
  · intro i
    obtain ⟨y,hy,hz⟩ := (h i).2.2
    exact ⟨y,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hy⟩,hz⟩

theorem batch (j : Fin l) (x : Assign E Q u)
    (m : Square F r) (g : Given Γ I q) (s : a.Ready Γ)
    (hn : 0 < Fintype.card E) (hl : 40*Fintype.card E ≤ r.limit) (hd : 32*q.size ≤ D) :
    Plan raw Γ (u * coded r l D (Fintype.card E)) fun Δ =>
      ∃ o, ∀ w, Δ.live w → BatchOK (I w) a j x o := by
  let P := fun i Δ => ∃ o, ∀ w, (Δ : View W F).live w → SampleOK (I w) a j (x i) o
  have z := Plan.uniform (P := P) (fun _ _ _ e ⟨o,h⟩ => ⟨o,fun w hw => h w (e.1 w hw)⟩)
    (fun i => sample j (x i) m g s hn hl hd)
  rw [Fintype.card_fin] at z
  refine z.post ?_
  intro Δ _ h
  choose o v using h
  exact ⟨(List.ofFn o).flatten,fun w hw => batching (fun i => v i w hw)⟩

def budget (r : Rate) (Q t u n L : ℕ) :=
  5*(Seed.prep Q t + u * coded r t (32*L) n)

theorem coded_mono (r : Rate) (D n : ℕ) (h : l ≤ t) :
    coded r l D n ≤ coded r t D n := by
  unfold coded runCost overhead box
  gcongr

theorem arithmetic_family [DecidableEq F] (m : Square F r)
    (hn : 0 < Fintype.card E) (hl : 40*Fintype.card E ≤ r.limit)
    (ht : 0 < t) (e : Q = 2^t) (u : ℕ) (q : Board E) :
    ∃ l, l ≤ t ∧ ∃ (a : Alphabet F (AlgebraicClosure F) l Q) (j : Fin l)
      (c : Assign E Q u → Arithmetic E), ∀ x I, I.board = q →
      let y := (c x).run I.data
      BatchOK I a j x y.value ∧ y.cost ≤ budget r Q t u (Fintype.card E) q.size := by
  let W := {I : Input E F // I.board = q}
  let input := fun w : W => w.val.data
  let Γ := Plan.initial input
  have g : Given Γ Subtype.val q :=
    ⟨fun w _ => w.property,fun i j => Γ.read ⟨(true,i,j),rfl⟩,
      fun i j => Γ.read ⟨(false,i,j),rfl⟩⟩
  obtain ⟨l,hp,hs,a,h⟩ := Seed.prepare F W ht e
  let j : Fin l := ⟨0,hp⟩
  have code (x : Assign E Q u) : ∃ c : Arithmetic E, ∀ w : W,
      BatchOK w.val a j x (c.run (input w)).value ∧
        (c.run (input w)).cost ≤ budget r Q t u (Fintype.card E) q.size := by
    have z := (h Γ).bind (fun Δ d s => (batch j x m (g.mono d) s hn hl (le_refl (32*q.size))).weaken
      (Nat.mul_le_mul_left u (coded_mono r _ _ hs)))
    exact z.extract (fun w o => BatchOK w.val a j x o) (fun _ hz => hz)
  choose c h using code
  exact ⟨l,hs,a,j,c,fun x I e => h x ⟨I,e⟩⟩

end
end Delta
