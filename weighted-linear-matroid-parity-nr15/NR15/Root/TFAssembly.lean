import NR15.Root.TFIssue
import NR15.Root.TFFirst

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

variable (tight : bounded K x.2.2.1 d) (small : d ≤ n+2) (logs : logFactor (Fintype.card I+1) ≤ n)
  (lower : Below F d n)
  (all₀ : Partition.Listed K h e χ p (Partition.cutoff (Fintype.card I) G x.2.2.1)
    univ (L++M) ∅ A)
  (ready : Seat.Ready e f (L++M) G x.2.2.1 x.2.2.2)
  (part : OrderedParts K h (Partition.cutoff (Fintype.card I) G x.2.2.1) T M ∅)
  (fund : carries G χ d T u)

include val h₀ tight small logs lower all₀ ready part fund
set_option maxHeartbeats 500000 in
theorem assembly :
    ∃ y, Nest.Work (machine F) (set x A L.length u) y
      (allowance χ G d n T + terminal χ G d) ∧ Issued K h f ρ G e χ p x.2.1 d y := by
  induction M generalizing T L u with
  | nil =>
    cases part
    rw [List.append_nil] at all₀ ready
    exact (completed val h₀ all₀ ready fund).imp fun _ v =>
      ⟨v.1.inc (Nat.le_add_left ..),v.2⟩
  | cons l M ih =>
    cases part with
    | cons z r fit _ _ rest =>
      have q : L.length < (L++l::M).length := by simp
      have y : L.length < A.1 := q.trans_eq all₀.coded.1.symm
      have b : Spells e l (A.2 L.length) := by
        have x := all₀.coded.2 _ q
        simpa using x
      have t : l ∈ L++l::M := by simp
      have act : ∃ B : Batch F, inked K h ρ e χ p x.2.1 (L++[l]) (accept u B) ∧
          permitted G χ d l.axes B ∧ Advance x A L.length u B (allowance χ G d n l.axes) := by
        cases l with
        | second =>
          have j : logFactor sz ≤ n := le_trans (Nat.log_mono_right (by omega)) logs
          exact direct_advance val h₀ z b y small j
        | first =>
          exact first_advance val h₀ z b y small logs lower
            (remote all₀.order ready t) tight fit (all₀.strict _ _ _ t) (all₀.tint _ t)
      obtain ⟨B,e₁,u₁,w⟩ := act
      obtain ⟨out,a,r₁⟩ := ih e₁ (by simpa using all₀)
        (by simpa using ready) rest (fund.step u₁ r)
      rw [List.length_append,List.length_singleton] at a
      rw [allowance_step (χ:=χ) (G:=G) r,Nat.add_assoc]
      exact ⟨out,w _ _ a,r₁⟩

end NR15.Root.TF
