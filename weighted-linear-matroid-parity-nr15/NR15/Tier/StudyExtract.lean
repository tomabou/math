import NR15.Tier.StudyLimit
/-! The physical arm lists assemble into exactly the real responses
selected by one common signed price ordering. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness.Endpoint
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Wedge.Recover
open NR15.Root.Tags NR15.Flag.Ordered NR15.Root.DNS.Spine NR15.Run
open NR15.Root.Flag (Sequence LexNormal)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable {d : Family e}
  (v : Crown.Valid d e.d.R (arrival t x a) e.Q)
  (r : e.Registered)
  {A : Sequence (Crown.Cells d) F}
  {ι : Crown.Cells d → ℕ} {B : Crown.Output F}
  (s₀ : Crown.Stored d e.d.R (arrival t x a) ι B)
  {N : ℕ} {Z₀ : ℝ}
local notation "χ" => Crown.ink d e.d.R (Front.paint b.n (Prod.fst (Prod.fst (arrival t x a))))

variable {o : OA.Output}
include v r s₀

theorem extract (y : e.Feedback)
    (lex : LexNormal (Crown.table d e.d.R (arrival t x a)) (Crown.owner d)
      univ (Crown.trial d e.d.R (arrival t x a)) (Crown.rank d) A)
    (free : LinearIndependent F (TF.emitted A))
    (z : OA.Shows ι (Crown.owner d) A o) (u : 1 ≤ Z₀) :
    let result := Decode.decodeAll t.x.pairs B.2.2 o
    Decode.PassAll (t.x.pairs,B.2.2,o) result (budget t Z₀) ∧
    ∃ key : Selection t.pairs → ℤ, Exterior.Price key ∧ (∀ K L, key K < key L → charge t x K ≤ charge t x L) ∧
      Decode.Lists t.x.pairs (Decode.project t.x.pairs (extra t.a)
        (greedy F y.shown key)) result := by
  let l := labels (Crown.label d) A
  have j := published v r y lex free
  have a₀ (i) := Decode.physical s₀.input.inj z s₀.labels j (fun _ => rfl) i
  obtain ⟨k,q,t₀⟩ := j.exact
  have eq : Set.range l = greedy F y.shown (Radix.key k (due t x)) := t₀
  have w (K L) (h : Radix.key k (due t x) K < Radix.key k (due t x) L) :
      charge t x K ≤ charge t x L := by
    rcases (Radix.earlier q).mp h with h|h
    · exact h.le
    exact h.1.le
  have m (i : Fin A.length) : #(l i) ≤ 2*t.rows + 2 :=
    short y w (eq ▸ (show l i ∈ Set.range l from ⟨i,rfl⟩))
  refine ⟨Decode.cost (budget_one t u) (amount (z.len.trans_le (length v r free)) u) ?_,
    _,Radix.price q _,w,?_⟩
  · intro i h
    let u₀ : Fin A.length := ⟨i,h.trans_eq z.len⟩
    have k := a₀ u₀
    refine ⟨k.2.trans (Nat.mul_le_mul_left 2 (m u₀)),?_⟩
    rw [show i = u₀.val from rfl,k.1.2,card_image_of_injective _ Fin.val_injective]
    exact m u₀
  apply Eq.mp (congrArg (fun V : Set (Selection t.pairs) =>
    Decode.Lists t.x.pairs (Decode.project t.x.pairs (Phase.extra t.a) V)
      (Decode.decodeAll t.x.pairs B.2.2 o)) eq)
  exact Decode.decode_ok (p:=t.x.pairs) (h:=Phase.extra t.a) (L:=l) j.inj (fun i => (a₀ i).1) z.len

end NR15.Tier.Study.Witness.Endpoint
