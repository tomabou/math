import FastLDMI.Arms.Dag.ExecProbe

/-! Chronological calls. An enter is followed by the entire child trace before execution resumes. -/

namespace FastLDMI.TrailPass
open Arms.Dag
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {M : I → Symbol I K} {o : Order I} {A L J s t w : Finset I}
    {P : Script I K} {i j k : I} {x y : Symbol I K} {n : ℕ}
    {φ ψ : I → I} {r : List (Arms.Dag.Part I K)}

abbrev Parts (I K : Type) := List (Arms.Dag.Part I K)

def splice (a b h : Parts I K) : Parts I K := a ++ h ++ b

def between (a b h g : Parts I K) : Parts I K :=
  a ++ h ++ [.enter] ++ g ++ b

theorem charge_append (o : Order I) (a b : Parts I K) :
    charge o (a ++ b) = charge o a + charge o b := by
  simp only [charge,bill,List.flatMap_append,List.map_append,List.sum_append]

theorem charge_splice (o : Order I) (a b h : Parts I K) :
    charge o (splice a b h) = charge o (a ++ b) + charge o h := by
  simp only [splice,charge_append]
  omega

theorem charge_between (o : Order I) (a b h g : Parts I K) :
    charge o (between a b h g) = charge o (a ++ [.enter] ++ b) + charge o h + charge o g := by
  simp only [between,charge_append]
  omega

end
end FastLDMI.TrailPass

/-! Before a recursive omission the temporary label is emitted. It is joined to the remaining script on return. -/

namespace FastLDMI.TrailPass
open Arms.Dag
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {M : I → Symbol I K} {o : Order I} {A L J s t w : Finset I}
    {P : Script I K} {i j k : I} {x y : Symbol I K} {n : ℕ}
    {φ ψ : I → I} {r : List (Arms.Dag.Part I K)}

inductive Narrow (d : Order I) (M : I → Symbol I K) (A : Finset I) (x y : Symbol I K) :
    Finset I → Finset I → Script I K → Parts I K → Prop
  | done {L} : d.last (L \ A) (x.atRow 0) (x.atRow 0) = none →
      Narrow d M A x y L L (.lift A y (.say x.e)) [.inner L A x,.simple,.done]
  | step {L J P i r} : d.last (L \ A) (x.atRow 0) (x.atRow 0) = some i →
      Narrow d M A x y (L.erase i) J P r →
      Narrow d M A x y L J (.fork (.add i (.lift A y (.say (M i).e))) P)
        (splice [.inner L A x,.retire L i,.simple,.enter] [.keepOut,.done] r)

theorem narrow_cost (p : Narrow o M A x y L J P r) :
    ExecThin o M A x y L J P (charge o r) := by
  induction p with
  | done u => exact .done u
  | step u _ h => rw [charge_splice]; exact .step u h

theorem narrow_run (p : ExecThin o M A x y L J P n) :
    ∃ r, Narrow o M A x y L J P r ∧ charge o r = n := by
  induction p with
  | done u => exact ⟨_,.done u,rfl⟩
  | step u _ h =>
    obtain ⟨r,e,t⟩ := h
    refine ⟨_,.step u e,?_⟩
    rw [charge_splice,t]
    rfl

end
end FastLDMI.TrailPass

/-! Each enter opens an entire child trace. The two-child rules use the first child's new live mask, color and representative in the second call. -/

namespace FastLDMI.TrailPass
open Arms.Dag
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {M : I → Symbol I K} {o : Order I} {A L J s t w : Finset I}
    {P : Script I K} {i j k : I} {x y : Symbol I K} {n : ℕ}
    {φ ψ : I → I} {r : List (Arms.Dag.Part I K)}

inductive DuelLog (o : Order I) (M : I → Symbol I K) (A : Finset I) (φ : I → I) :
    Finset I → Finset I → I → Symbol I K → Finset I → I →
    Finset I → Finset I → I → Script I K → Parts I K → Prop
  | dark {L s i} {x : Symbol I K} {t j J P n} :
      seen A (x.mask t) = false → Narrow o M A (x.mask t) (M j) L J P n →
      DuelLog o M A φ L s i x t j J (s ∪ t) j P
        (splice [.endpoint L A x (M j) t,.enter] [.fuse s t,.done] n)
  | leaf {L s i} {x : Symbol I K} {t j} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = none →
      DuelLog o M A φ L s i x t j L (s ∪ t) j (.say (x.minor (M j)))
        [.endpoint L A x (M j) t,.emitPair,.fuse s t,.done]
  | outside {L s i} {x : Symbol I K} {t j k J P n} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k ≠ 0 →
      seen A (trial M x t j k) = false →
      Narrow o M A (trial M x t j k) (M j) L J P n →
      DuelLog o M A φ L s i x t j J (s ∪ t) j P
        (splice [.endpoint L A x (M j) t,.check,.dual A x (M j) t k,.enter] [.fuse s t,.done] n)
  | omitZero {L s i} {x : Symbol I K} {t j k J w b P n} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k = 0 → k ∉ A →
      DuelLog o M A φ (L.erase k) s i x t j J w b P n →
      DuelLog o M A φ L s i x t j J w b
        (.fork (.add k (.lift A (M j) (.say (M k).e))) P)
        (splice [.endpoint L A x (M j) t,.check,.retire L k,.simple,.enter] [.keepOut,.done] n)
  | omitTemp {L s i} {x : Symbol I K} {t j k J w b P n} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k ≠ 0 →
      seen A (trial M x t j k) = true → k ∉ A →
      DuelLog o M A φ (L.erase k) s i x t j J w b P n →
      DuelLog o M A φ L s i x t j J w b
        (.fork (.add k (.lift A (trial M x t j k) (.say (M k).e))) P)
        (splice [.endpoint L A x (M j) t,.check,.dual A x (M j) t k,.retire L k,.simple,.enter] [.keepOut,.done] n)
  | pair {L s i} {x : Symbol I K} {t j k g a h b R w c P J U d Q n m} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k = 0 → k ∈ A →
      Arrange (color A φ (φ k)) (φ k) t j g a h b →
      DuelLog o M A φ L g a (M a) h b R w c P n →
      DuelLog o M A φ R s i x w c J U d Q m →
      DuelLog o M A φ L s i x t j J U d
        (.fork (firstPart M A φ k P) (.lift w (M j) Q))
        (between [.endpoint L A x (M j) t,.check,.choice A φ k,.sort,.enter]
          [.pairOut,.done] n m)
  | temp {L s i} {x : Symbol I K} {t j k R w c P J U d Q n m} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k ≠ 0 →
      seen A (trial M x t j k) = true → k ∈ A →
      DuelLog o M A φ L ∅ k (trial M x t j k) (color A φ (φ k)) (φ k) R w c P n →
      DuelLog o M A φ R t j (M j) w c J U d Q m →
      DuelLog o M A φ L s i x t j J (s ∪ U) d
        (.fork (firstPart M A φ k P) (.lift w (trial M x t j k) Q))
        (between [.endpoint L A x (M j) t,.check,.dual A x (M j) t k,.choice A φ k,.empty,.enter]
          [.pairOut,.fuse s U,.done] n m)

theorem duel_cost (p : DuelLog o M A φ L s i x t j J w k P r) :
    ExecDuel o M A φ L s i x t j J w k P (charge o r) := by
  induction p with
  | dark a u => rw [charge_splice]; exact .dark a (narrow_cost u)
  | leaf a b => exact .leaf a b
  | outside a b c d u => rw [charge_splice]; exact .outside a b c d (narrow_cost u)
  | omitZero a b c d _ u => rw [charge_splice]; exact .omitZero a b c d u
  | omitTemp a b c d e _ u => rw [charge_splice]; exact .omitTemp a b c d e u
  | pair a b c d e _ _ u v => rw [charge_between]; exact .pair a b c d e u v
  | temp a b c d e _ _ u v => rw [charge_between]; exact .temp a b c d e u v

theorem duel_run (p : ExecDuel o M A φ L s i x t j J w k P n) :
    ∃ r, DuelLog o M A φ L s i x t j J w k P r ∧ charge o r = n := by
  induction p with
  | dark a u =>
    obtain ⟨r,h,d⟩ := narrow_run u
    refine ⟨_,.dark a h,?_⟩
    rw [charge_splice,d]
    rfl
  | leaf a b => exact ⟨_,.leaf a b,rfl⟩
  | outside a b c d u =>
    obtain ⟨r,h,e⟩ := narrow_run u
    refine ⟨_,.outside a b c d h,?_⟩
    rw [charge_splice,e]
    rfl
  | omitZero a b c d _ u =>
    obtain ⟨r,h,e⟩ := u
    refine ⟨_,.omitZero a b c d h,?_⟩
    rw [charge_splice,e]
    rfl
  | omitTemp a b c d e _ u =>
    obtain ⟨r,h,f⟩ := u
    refine ⟨_,.omitTemp a b c d e h,?_⟩
    rw [charge_splice,f]
    rfl
  | pair a b c d e _ _ u v =>
    obtain ⟨r,h,f⟩ := u
    obtain ⟨s,g,l⟩ := v
    refine ⟨_,.pair a b c d e h g,?_⟩
    rw [charge_between,f,l]
    rfl
  | temp a b c d e _ _ u v =>
    obtain ⟨r,h,f⟩ := u
    obtain ⟨s,g,l⟩ := v
    refine ⟨_,.temp a b c d e h g,?_⟩
    rw [charge_between,f,l]
    rfl

end
end FastLDMI.TrailPass
