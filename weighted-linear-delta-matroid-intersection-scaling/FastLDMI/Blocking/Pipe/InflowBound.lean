import FastLDMI.Blocking.Pipe.Coherence

/-! Charging all new labels of the receiver. Each native root can need one separate alias for ingress. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

def arrivals (p : Ports X) (c : Machine I X) (U : Finset I) (Z : Finset X)
    (ms : List (Mail X I K)) :=
  ((U.image c.ord ∪ serials p ms) ∪ Z.image p.copyTag) ∪
    (U ∩ c.H).image (p.copyTag ∘ c.ord)

theorem Mailroom.entry (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (g : U ⊆ L \ S) (t : Inlet c (L \ S) p ms e x) :
    e ∈ arrivals p c U Z ms := by
  unfold arrivals
  cases t with
  | @bare i h m =>
    have v : p.serial i.number ∈ serials p ms :=
      List.mem_toFinset.mpr <| List.mem_map.mpr
        ⟨i,List.mem_filter.mpr ⟨h,by simp [Mail.anonymous,m]⟩,rfl⟩
    exact mem_union.mpr (.inl <| mem_union.mpr (.inl <| mem_union.mpr (.inr v)))
  | named m =>
    unfold Ports.rename
    split
    · next h =>
      obtain ⟨i,f,w,_⟩ := (r.memo _ _ m).resolve_left
        (fun a => disjoint_left.mp r.extra a (public_sub h))
      exact mem_union.mpr (.inl <| mem_union.mpr (.inl <| mem_union.mpr
        (.inl (mem_image.mpr ⟨_,f,w⟩))))
    next h =>
      rcases r.memo _ _ m with k|⟨i,f,rfl,_⟩
      · exact mem_union.mpr (.inl <| mem_union.mpr (.inr (mem_image_of_mem _ k)))
      have a : i ∈ c.H := by
        by_contra n
        exact h (mem_image_of_mem _ (mem_sdiff.mpr ⟨g f,n⟩))
      exact mem_union.mpr (.inr (mem_image.mpr ⟨_,mem_inter.mpr ⟨f,a⟩,rfl⟩))

theorem arrivals_le (d : ms.countP Mail.anonymous + Z.card ≤ n₁) :
    (arrivals p c U Z ms).card ≤ U.card + n₁ + (U ∩ c.H).card := by
  apply le_trans (card_union_le ..)
  refine Nat.add_le_add ?_ card_image_le
  apply le_trans (card_union_le ..)
  apply le_trans (Nat.add_le_add (card_union_le ..) card_image_le)
  have b := serials_le (ms:=ms) (p:=p)
  have e : (U.image c.ord).card ≤ U.card := card_image_le
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
