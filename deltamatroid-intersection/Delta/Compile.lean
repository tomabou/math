module

public import Delta.Exhaustive

/-! A single finite decision program for the general signed input. -/
@[expose] public section

namespace Delta
open Accounting
noncomputable section

variable {F K : Type*} [Field F] [Field K] {E : Type} [Fintype E] [DecidableEq E]
    {l Q t u : ℕ} {r : Rate}

def Favorable (I : Input E F) (a : Alphabet F K l Q) (j : Fin l) (x : E → Fin Q) :=
  let H := I.map a.chart.f
  ∃ U, H.MinLoss U ∧ H.ψ (a.value j ∘ x) star = ↑(2*H.loss U)

def OutputOK (I : Input E F) (a : Alphabet F K l Q) (j : Fin l) (x : Assign E Q u) (o : Reply E) :=
  I.Sound o ∧ ((∃ i, Favorable I a j (x i)) → I.Success o)

theorem BatchOK.finish {I : Input E F} {a : Alphabet F K l Q} {j : Fin l} {x : Assign E Q u}
    {o : List (Reply E)} (h : BatchOK I a j x o) (hl : l ≤ t) :
    OutputOK I a j x (finish I.w o).value ∧
    (finish I.w o).cost ≤ 2*Fintype.card E+4 + (10*Fintype.card E+8)*(u*t) := by
  obtain ⟨b,s,f⟩ := h
  obtain ⟨hw,hc⟩ := finish_spec I o
  refine ⟨⟨hw.sound s,?_⟩,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (b.trans (Nat.mul_le_mul_left _ hl))) _)⟩
  rintro ⟨i,U,hu,hg⟩
  obtain ⟨y,hy,z⟩ := f i
  exact hw.success s hy ((I.success_map a.chart.f y).mp (z.success hu hg))

variable [DecidableEq F]

def Verified (M : Machine E t u) (I : Input E F) (r : Rate) :=
  ∃ (l : ℕ) (a : Alphabet F (AlgebraicClosure F) l (2^t)) (j : Fin l), ∀ x,
    let y := M.run I x
    OutputOK I a j (decodeBits E t u x) y.value ∧ y.cost ≤ charge r t u (Fintype.card E) I.size

/-- The recovery algorithm by itself. The input cap B may be arbitrarily
large. Its value is absent from the cost bound, which uses the actual size. -/
theorem recoveryTree (m : Square F r) (hn : 0 < Fintype.card E)
    (hl : 40*Fintype.card E ≤ r.limit) (ht : 0 < t) (u B : ℕ) :
    ∃ p : Tree E t u, ∀ I : Input E F, I.size ≤ B →
      ∃ (l : ℕ) (a : Alphabet F (AlgebraicClosure F) l (2^t)) (j : Fin l), ∀ x,
        let y := p.execute I x
        OutputOK I a j (decodeBits E t u x) y.value ∧
        5*Fintype.card E+4 + y.cost ≤ charge r t u (Fintype.card E) I.size := by
  choose l hs a j c code using arithmetic_family m hn hl ht rfl u
  let f := fun (b : Board E) (x : Tape E t u) => c b (decodeBits E t u x)
  obtain ⟨p,hp⟩ := Gate.load B f
  refine ⟨p,fun I hb => ⟨_,a I.board,j I.board,?_⟩⟩
  intro x
  let n := Fintype.card E
  let L := I.size
  let z := (f I.board x).run I.data
  have hz : BatchOK I (a I.board) (j I.board) (decodeBits E t u x) z.value ∧
      z.cost ≤ budget r (2^t) t u n L := code I.board _ I rfl
  have hfin := hz.1.finish (hs I.board)
  obtain ⟨hv,hc⟩ := hp I.board x hb
  have hc' : (p.run I.board x).cost ≤ 8*L + 2*(u*(n*t)) := by
    simp only [Bit,Fintype.card_prod,Fintype.card_fin] at hc
    exact hc
  simp only [Tree.execute,Timed.bind,hv]
  exact ⟨hfin.1,Nat.add_le_add_left (Nat.add_le_add hc' (Nat.add_le_add hz.2 hfin.2)) _⟩

/-- One fixed finite program for all signed weights. The second branch is
entered only when the size of this very input pays for its full cost. -/
theorem compile (m : Square F r) (hn : 0 < Fintype.card E)
    (hl : 40*Fintype.card E ≤ r.limit) (ht : 0 < t) (u : ℕ) :
    ∃ M : Machine E t u, ∀ I : Input E F, Verified M I r := by
  let B := Exhaustive.threshold (Fintype.card E)
  obtain ⟨p,hp⟩ := recoveryTree m hn hl ht u B
  obtain ⟨q,hq⟩ := Exhaustive.tree E F t u
  let M : Machine E t u := ⟨B,p,q⟩
  refine ⟨M,fun I => ?_⟩
  by_cases hb : I.size ≤ B
  · obtain ⟨l,a,j,h⟩ := hp I hb
    refine ⟨l,a,j,fun x => ?_⟩
    have hsel : M.select I.size = p := ite_eq_left hb
    obtain ⟨eq,c⟩ := M.run_spec I x hn
    rw [hsel] at eq c
    exact ⟨eq.symm ▸ (h x).1,c.trans (h x).2⟩
  · obtain ⟨l,hpos,_,a,_⟩ := Seed.prepare F Unit ht rfl
    refine ⟨l,a,⟨0,hpos⟩,fun x => ?_⟩
    have hsel : M.select I.size = q := ite_eq_right hb
    obtain ⟨eq,c⟩ := M.run_spec I x hn
    rw [hsel] at eq c
    obtain ⟨hs,hv,hc⟩ := hq I x
    refine ⟨⟨eq.symm ▸ hs,fun _ => eq.symm ▸ hv⟩,c.trans (Nat.add_le_add_left ?_ _)⟩
    change _ ≤ B at hc
    omega

end
end Delta
