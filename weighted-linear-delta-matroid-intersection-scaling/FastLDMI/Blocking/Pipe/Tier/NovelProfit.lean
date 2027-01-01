import FastLDMI.Blocking.Pipe.Tier.NovelTied

/-! Input width pays for output width. A clean comparison also frees one credit for the expensive events. -/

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


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

def credit (c : Machine I X) (O F : Finset X) (s : Tape X I K Y) :=
  (c.available s O).card + 2 * pieces c s F

def Profit (c : Machine I X) (O F : Finset X) (m : Y → ℕ) (s : Tape X I K Y)
    (j : Packet I X K) (t : Tape X I K Y) (k : ℕ) : Prop :=
  t.demand m + credit c O (j.names F) t + F.card + k ≤
    s.demand m + credit c O F s + (j.names F).card + first F j

omit [Fintype I] in
theorem width :
    (j.names F).card ≤ F.card + 1 + first F j := by
  by_cases m : j.a ∈ F
  · rw [Packet.names,insert_eq_of_mem m]
    exact (card_insert_le ..).trans (Nat.le_add_right ..)
  by_cases n : j.b ∈ F
  · rw [Packet.names,insert_eq_of_mem (mem_insert_of_mem n)]
    exact (card_insert_le ..).trans (Nat.le_add_right ..)
  rw [first,if_pos ⟨m,n⟩,Packet.names]
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)

omit [Fintype I] in
theorem Profit.trivial (u : Ready A S L c okay s₀)
    (v : Stage s₀ s₁ n₀) (l : F ⊆ s₀.book.used) (h : O ⊆ F)
    (t : s₁.book.key j.a = s₁.book.key j.b)
    (p : s₁.demand m = s₀.demand m) : Profit c O F m s₀ j s₁ 0 := by
  have d := pieces_le u v l
  have z := tied_cost (F:=F) (c:=c) t
  have w := first_size (F:=F) (j:=j)
  have r := card_le_card (v.available u (h.trans l))
  unfold Profit credit
  omega

theorem Profit.clean (u : Ready A S L c okay s₀)
    (v : Admissible c S L F s₀ j) (l : F ⊆ s₀.book.used) (h : O ⊆ F)
    (t : Stage (j.start s₀) p₀.next n₀)
    (a : Limit c m (j.start s₀) (j.names O) p₀ n₁)
    (e : p₀.reply = .loss W)
    (p : Clean c (j.start s₀) j.a j.b)
    (q : p₀.next.book.key j.a = p₀.next.book.key j.b) :
    Profit c O F m s₀ j p₀.next 1 := by
  have w := width (F:=F) (j:=j)
  have b := admission u l v
  obtain ⟨y,z,_⟩ := v.activate u
  have r := card_le_card (z.available u (h.trans l))
  have L := (v.deposit (m:=m) u l).used
  have d : (j.start s₀).demand m = s₀.demand m := by
    rw [Tape.demand,Packet.static.1,Packet.static.2.1];rfl
  unfold Profit credit
  by_cases i : c.proxy p₀.next j.a = none
  · have n := free_demand (O:=O) a e p i ((absent_iff q).mp i)
    have f := merged y t L Packet.left Packet.right p q
    omega
  have n := loose_demand (a₁:=j.a) (a₂:=j.b) (O:=O) a e
  rw [loose,loose,if_pos p.2.1,if_pos p.2.2] at n
  have f := two_closed y t L Packet.left Packet.right p i (mt (absent_iff q).mpr i)
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

