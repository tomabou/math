import GeneralMatching.Step.CropCode

/-! 記録検査が失敗したときには、探索を直前の状態から始める。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


abbrev Verdict := Option (ℕ × Stage)

def certify (p : Near.Plan) (n Q k D V : ℕ) (a : Crop) : Verdict :=
  (Peel.compute n a.2.2.2.1).elim none fun z => some (harvest p n Q k D V a z)

def Accepted (G : Network) (n k d t : ℕ) (o : Verdict) : Prop :=
  ∀ z, o = some z → Progress G n k d t z

def checkCost (p : Near.Plan) (n : ℕ) := gatherCost p n + 11400*(n+1)*2^n+420

theorem checkCost_bound (p : Near.Plan) : Growth.Bound p.D p.degree (checkCost p) := by
  have small := (((Growth.Bound.log p.D).plus 1).times 11400).mul (Chain.pow_bound p.Dpos)
  exact (((gatherCost_bound p).add small).plus 420).cast (by unfold Near.Plan.degree; omega)

namespace P
open WM.Machine WM.Machine.Code
def certify (p : Near.Plan) : Code ℝ (fun x : Batch × ℕ × Crop =>
    GM.certify p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) :=
  let e := (arg.fst.fst.pair arg.snd.snd.snd.snd.snd.fst).seq Peel.P.compute
  let b := arg.fst.snd
  caseOpt e (atom .none)
    (((arg.fst.fst.pair (b.fst.pair (b.snd.pair arg.snd))).seq (harvest p)).unary .some)
end P

variable {p : Near.Plan} {k : ℕ} {a : Crop}

theorem ReadyCrop.certify (b : ReadyCrop n Q a F G K T y t) (s : Space n Q G)
    (good : Near.Good p n) (width : D ≤ Q) {d₀ t₀ : ℕ}
    (step : ∀ m t', Region (upper F G.toEnds) F.R T m → Retained m D t t' →
      Phase.Success G.V.card k d₀ t₀ m.deficit (∑ i ∈ m.V, t' i) ∧
      Marked F G m (Phase.width G.V.card (Phase.next k m.deficit)) (restart k m.deficit t')) :
    let o := GM.certify p n Q k D G.V.card a
    (o = none → ¬Independent (upper F G.toEnds) T) ∧ Accepted G n k d₀ t₀ o ∧
    (P.certify p).time ((n,Q,k,D),G.V.card,a) ≤ checkCost p n := by
  have spec := Peel.compute_spec (b.fit s) b.edges
  have len := (b.edges.bound (fun i hi => mem_range.mp (s.edges (b.sub hi)))).trans s.capacity
  have cost := (Peel.P.compute_time (b.fit s) b.edges).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)
  dsimp only [GM.certify]
  unfold P.certify checkCost
  scalar_time
  cases e : Peel.compute n a.2.2.2.1 with
  | none =>
    rw [e] at spec
    refine ⟨fun _ => spec,(fun z h => by cases h),?_⟩
    simp only [Option.elim]; omega
  | some z =>
    rw [e] at spec
    obtain ⟨ok,A,B,H,split⟩ := spec
    obtain ⟨post,spent⟩ := harvest_spec b s ok split good width step
    refine ⟨by simp [Option.elim],fun z' h => ?_,?_⟩
    · exact (Option.some.inj h) ▸ post
    · simp only [Option.elim]; omega

end
end GM

