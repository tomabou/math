import FastLDMI.Blocking.Pipe.PeriodRun

/-! Every skipped terminal pair is impossible. Reconstructing a winner after the accepted mergers preserves optimal order and kills or pivots every charged row. -/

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

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {D₀ : Type} {stamp : ℕ → X} {v₀ v₁ v₂ : d.Queue}

variable {bid : Bid D₀ I K} {bids failed pending : List (Bid D₀ I K)}

variable {out out' : Ending D₀ d} {hit : Hit D₀ I K}

structure VerifiedPeriod (A : I → I → K) (S L : Finset I)
    (φ : I → I) (out : Ending D₀ d) : Prop where
  final : Palette A S L out.colors
  merged : Coarse (L \ S) φ out.colors
  rejects : ∀ q ∈ out.failed, Closed A S L q.x q.y
  won : ∀ hit, out.winner = some hit →
    Won A S L hit.request.x hit.request.y hit.paid hit.plan
  cost : (invoices (L \ S) φ out.paid).card + ((L \ S).image out.colors).card ≤
    ((L \ S).image φ).card + out.failed.length + (out.spent ∩ (L \ S)).card

theorem Scan.valid (g : SoundSink A S L d.sink) (h : Guide A S L)
    (v : Palette A S L φ) (p : Scan o S L stamp d v₀ φ bids out) :
    VerifiedPeriod A S L φ out := by
  induction p with
  | stop => exact ⟨v,.refl,by simp [Ending.empty],by simp [Ending.empty],
      by simp [Ending.empty,Ending.spent,invoices]⟩
  | @success s ψ b qs t plan R w =>
    refine ⟨v,.refl,by simp [Ending.found],?_,?_⟩
    · intro hit m
      cases m
      exact w.prize g
    change (invoices (L \ S) ψ R).card + ((L \ S).image ψ).card ≤
      ((L \ S).image ψ).card + 0 + (R ∩ (L \ S)).card
    simpa only [add_zero,zero_add,add_comm] using
      Nat.add_le_add_left (show (invoices (L \ S) ψ R).card ≤ (R ∩ (L \ S)).card
        from card_image_le) ((L \ S).image ψ).card
  | @pass s ψ b qs t W R a w z ih =>
    obtain ⟨f,u,l,r⟩ := w.loss g h v
    obtain ⟨q,y,j,m,k⟩ := ih r
    refine ⟨q,(recolored _ _ _).trans y,?_,m,?_⟩
    · intro i x
      rcases List.mem_cons.mp x with rfl|b
      · exact f
      exact j _ b
    have t := invoices_loss (R:=a.paid) (φ:=ψ) u l
    simp only [Ending.prepend,Ending.spent,List.length_cons] at k ⊢
    omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
