import FastLDMI.Arms.Dag.ExecThin

/-! # Costed execution of a comparison. The controller reads a scalar
flag and an optional row from the initial sweep, followed by a second
flag for the temporary column if it is needed. -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]

inductive ExecDuel (o : Order I) (M : I → Symbol I K) (A : Finset I) (φ : I → I) :
    Finset I → Finset I → I → Symbol I K → Finset I → I →
    Finset I → Finset I → I → Script I K → ℕ → Prop
  | dark {L s i} {x : Symbol I K} {t j J P n} :
      seen A (x.mask t) = false → ExecThin o M A (x.mask t) (M j) L J P n →
      ExecDuel o M A φ L s i x t j J (s ∪ t) j P
        (charge o [.endpoint L A x (M j) t,.enter,.fuse s t,.done]+n)
  | leaf {L s i} {x : Symbol I K} {t j} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = none →
      ExecDuel o M A φ L s i x t j L (s ∪ t) j (.say (x.minor (M j)))
        (charge o [.endpoint L A x (M j) t,.emitPair,.fuse s t,.done])
  | outside {L s i} {x : Symbol I K} {t j k J P n} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k ≠ 0 →
      seen A (trial M x t j k) = false →
      ExecThin o M A (trial M x t j k) (M j) L J P n →
      ExecDuel o M A φ L s i x t j J (s ∪ t) j P
        (charge o [.endpoint L A x (M j) t,.check,.dual A x (M j) t k,.enter,.fuse s t,.done]+n)
  | omitZero {L s i} {x : Symbol I K} {t j k J w b P n} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k = 0 → k ∉ A →
      ExecDuel o M A φ (L.erase k) s i x t j J w b P n →
      ExecDuel o M A φ L s i x t j J w b
        (.fork (.add k (.lift A (M j) (.say (M k).e))) P)
        (charge o [.endpoint L A x (M j) t,.check,.retire L k,.simple,.enter,.keepOut,.done]+n)
  | omitTemp {L s i} {x : Symbol I K} {t j k J w b P n} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k ≠ 0 →
      seen A (trial M x t j k) = true → k ∉ A →
      ExecDuel o M A φ (L.erase k) s i x t j J w b P n →
      ExecDuel o M A φ L s i x t j J w b
        (.fork (.add k (.lift A (trial M x t j k) (.say (M k).e))) P)
        (charge o [.endpoint L A x (M j) t,.check,.dual A x (M j) t k,.retire L k,.simple,.enter,.keepOut,.done]+n)
  | pair {L s i} {x : Symbol I K} {t j k g a h b R w c P J U d Q n m} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k = 0 → k ∈ A →
      Arrange (color A φ (φ k)) (φ k) t j g a h b →
      ExecDuel o M A φ L g a (M a) h b R w c P n →
      ExecDuel o M A φ R s i x w c J U d Q m →
      ExecDuel o M A φ L s i x t j J U d
        (.fork (firstPart M A φ k P) (.lift w (M j) Q))
        (charge o [.endpoint L A x (M j) t,.check,.choice A φ k,.sort,.enter,.enter,.pairOut,.done]+n+m)
  | temp {L s i} {x : Symbol I K} {t j k R w c P J U d Q n m} :
      seen A (x.mask t) = true →
      o.last L ((x.mask t).atRow 0) (view M 0 j) = some k → (M j).r k ≠ 0 →
      seen A (trial M x t j k) = true → k ∈ A →
      ExecDuel o M A φ L ∅ k (trial M x t j k) (color A φ (φ k)) (φ k) R w c P n →
      ExecDuel o M A φ R t j (M j) w c J U d Q m →
      ExecDuel o M A φ L s i x t j J (s ∪ U) d
        (.fork (firstPart M A φ k P) (.lift w (trial M x t j k) Q))
        (charge o [.endpoint L A x (M j) t,.check,.dual A x (M j) t k,.choice A φ k,.empty,.enter,.enter,.pairOut,.fuse s U,.done]+n+m)

end FastLDMI.Arms.Dag
