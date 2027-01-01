import FastLDMI.Blocking.Pipe.Tier.NovelCut

/-! A comparison of two previously free components earns one unit, shared between full residuals and new output pairs. -/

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

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Conveyor

open Classical in
def token (c : Machine I X) (s : Tape X I K Y) (a b : X) :=
  if Clean c s a b then 1 else 0

theorem project_bound
    (ctx : Context A S L c φ ψ) (j : Supplied A S L c φ s₀ q)
    (v : Compare A S L c (logged sink) φ ψ s₀ q p₀)
    (trail : TrailB I X K) :
    Tight (followB true A S L c) true c ⟨φ,Face.arg q,trail⟩ s₀ q.tree p₀
      (part q.tree p₀.paid) := by
  obtain ⟨sz,w,p⟩ := project_compare v true trail
  exact ⟨_,w,p.relax (Subset.refl _) le_rfl (w.bound (j.route.distinct ctx.scheme)).1⟩

theorem token_budget
    (g : Deck.Good A S L c.H ok (logged sink))
    (h : Access c (L \ S) F) (ctx : Context A S L c φ ψ)
    (u : Ready A S L c ok s₀)
    (j : Supplied A S L c φ s₀ q)
    (n : units q.tree ≤ s₀.spare.length)
    (pool : Pool c (L \ S) O F)
    (a : SuppliedNames c φ s₀ q F p₀.paid)
    (v : Compare A S L c (logged sink) φ ψ s₀ q p₀)
    (d : p₀.reply = .loss W)
    (w : r.L = L \ c.H)
    (trail : TrailB I X K) :
    ∃ fee ≤ part q.tree p₀.paid,
      Tight (followB true A S L c) true c ⟨φ,Face.arg q,trail⟩ s₀ q.tree p₀ fee ∧
      (c.available s₀ O ⊆ c.available p₀.next O → q.tree.splits ≤ 1 →
       10 * expense r p₀.next + fee ≤ 10 * expense r s₀ + 10 * token c s₀ q.a q.b) := by
  have charge := project_bound ctx j v trail
  cases v with
  | @skip s p R tr k =>
    refine ⟨0,Nat.zero_le _,close_tight (tight_bypass
      (parent:=⟨φ,Face.arg q,trail⟩) k q.tree) (L \ S) ∅ ∅ ψ,?_⟩
    intro _ _
    rw [argument_price,Nat.add_zero]
    exact (Nat.mul_le_mul_left _ (bypass_budget (s₁:=s) u j.x.1 j.y.1 k)).trans (Nat.le_add_right ..)
  | @flat s p R tr t l k =>
    refine ⟨_,flatFee_one.trans ((show 1 ≤ 2 by decide).trans part_pos),
      close_tight (tight_root t l k) (L \ S) ∅ ∅ ψ,?_⟩
    intro m _
    cases p with
    | some => rw [Argument.seal,Notice.reply_retire] at d; contradiction
    | none =>
      have y := k.valid g u j.x j.y (j.flat l)
      have z := argument_stage (S:=S) (L:=L) (q:=q) (ψ:=ψ) (p₀:=Notice.out s q.b none R tr)
      have b := pool.has.trans a.active
      have i := m.trans (z.available y.post (b.trans y.growth.progress.sub))
      have f : Required c O R := fun i m n =>
        pool.own _ (u.diag.roots _ (u.diag.later n)).1 (a.before.cover _ m n).1
      have x := flat_budget g u j.x j.y (j.flat l) k w f b i
      rw [argument_price,token,if_pos t]
      change 10 * expense r s + _ ≤ _
      omega
  | win => rw [Argument.seal,Notice.reply_retire] at d; contradiction
  | @cont e μ k t₁ t₂ p Z y l f x i z o =>
    refine ⟨_,le_rfl,charge,?_⟩
    intro m b
    have h₀ := fork_budget (r:=r) g h ctx u j n pool f x i z o a.before d b m
    have h₁ := part_le (t₀:=q.tree) (R:=(q.seal S L ψ
      ((q.cont L k Z p y).connect e (q.lender k))).paid)
    unfold units at h₁
    rw [connect_price,token,if_pos l]
    omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

