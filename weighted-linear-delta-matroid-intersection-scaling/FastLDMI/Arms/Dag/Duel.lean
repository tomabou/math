import FastLDMI.Arms.Dag.Thin

/-! # Control flow of a two-column comparison

The arbitrary probe does not occur in a guard. The only temporary column
is the later argument of a comparison with an empty first coalition.
The output mask J, new coalition and root are the all-failure outcome.
-/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [LinearOrder I] [Field K]

inductive Arrange (s : Finset I) (i : I) (t : Finset I) (j : I) :
    Finset I → I → Finset I → I → Prop
  | keep : j ≤ i → Arrange s i t j s i t j
  | flip : i < j → Arrange s i t j t j s i

def firstPart (M : I → Symbol I K) (A : Finset I) (φ : I → I)
    (k : I) (P : Script I K) : Script I K :=
  .add k (.lift (color A φ (φ k)) (M k) P)

abbrev trial (M : I → Symbol I K) (x : Symbol I K) (t : Finset I) (j k : I) :=
  (x.mask t).diff (M j) k

inductive Duel (M : I → Symbol I K) (A : Finset I) (φ : I → I) :
    Finset I → Finset I → I → Symbol I K → Finset I → I →
    Finset I → Finset I → I → Script I K → Prop
  | dark {L s i} {x : Symbol I K} {t j J P} :
      ¬Ordinary A ((x.mask t).atRow 0) → Thin M A (x.mask t) (M j) L J P →
      Duel M A φ L s i x t j J (s ∪ t) j P
  | leaf {L s i} {x : Symbol I K} {t j} :
      Ordinary A ((x.mask t).atRow 0) →
      Quiet L ((x.mask t).atRow 0) (view M 0 j) →
      Duel M A φ L s i x t j L (s ∪ t) j (.say (x.minor (M j)))
  | outside {L s i} {x : Symbol I K} {t j k J P} :
      Ordinary A ((x.mask t).atRow 0) →
      Last L ((x.mask t).atRow 0) (view M 0 j) k → (M j).r k ≠ 0 →
      ¬Ordinary A ((trial M x t j k).atRow 0) →
      Thin M A (trial M x t j k) (M j) L J P →
      Duel M A φ L s i x t j J (s ∪ t) j P
  | omitZero {L s i} {x : Symbol I K} {t j k J w b P} :
      Ordinary A ((x.mask t).atRow 0) →
      Last L ((x.mask t).atRow 0) (view M 0 j) k → (M j).r k = 0 → k ∉ A →
      Duel M A φ (L.erase k) s i x t j J w b P →
      Duel M A φ L s i x t j J w b
        (.fork (.add k (.lift A (M j) (.say (M k).e))) P)
  | omitTemp {L s i} {x : Symbol I K} {t j k J w b P} :
      Ordinary A ((x.mask t).atRow 0) →
      Last L ((x.mask t).atRow 0) (view M 0 j) k → (M j).r k ≠ 0 →
      Ordinary A ((trial M x t j k).atRow 0) → k ∉ A →
      Duel M A φ (L.erase k) s i x t j J w b P →
      Duel M A φ L s i x t j J w b
        (.fork (.add k (.lift A (trial M x t j k) (.say (M k).e))) P)
  | pair {L s i} {x : Symbol I K} {t j k g a h b R w c P J U d Q} :
      Ordinary A ((x.mask t).atRow 0) →
      Last L ((x.mask t).atRow 0) (view M 0 j) k → (M j).r k = 0 → k ∈ A →
      Arrange (color A φ (φ k)) (φ k) t j g a h b →
      Duel M A φ L g a (M a) h b R w c P →
      Duel M A φ R s i x w c J U d Q →
      Duel M A φ L s i x t j J U d
        (.fork (firstPart M A φ k P) (.lift w (M j) Q))
  | temp {L s i} {x : Symbol I K} {t j k R w c P J U d Q} :
      Ordinary A ((x.mask t).atRow 0) →
      Last L ((x.mask t).atRow 0) (view M 0 j) k → (M j).r k ≠ 0 →
      Ordinary A ((trial M x t j k).atRow 0) → k ∈ A →
      Duel M A φ L ∅ k (trial M x t j k) (color A φ (φ k)) (φ k) R w c P →
      Duel M A φ R t j (M j) w c J U d Q →
      Duel M A φ L s i x t j J (s ∪ U) d
        (.fork (firstPart M A φ k P) (.lift w (trial M x t j k) Q))

end FastLDMI.Arms.Dag
