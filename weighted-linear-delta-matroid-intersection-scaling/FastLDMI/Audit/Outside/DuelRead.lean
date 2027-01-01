import FastLDMI.Audit.Outside.Duel

/-! A valid Polish log yields a run, and any successful run parses a
valid prefix. Determinacy therefore follows from the prefix lemma. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
open Finset LDMI Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K}

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {d : PathLog I X K} {f : FlatLog I X K} {g : DuelLog I X K}
    {ψ : I → I} {v : CacheBook I X K} {s : Sides I}

theorem parse_duel (w : Zone I X K) (ψ : I → I) (v : Bk) (s : Si) (a : g.valid)
    (st : List St) (rs : List Rp) :
    Duel w ψ (g.strokes ++ st) (g.answers ++ rs) v s st rs (duelMachine w ψ g v s) := by
  induction g generalizing v s st rs with
  | same => exact .same
  | proxy b c i j u l d => exact .proxy (parse_path w v (d:=d) a st rs)
  | empty => exact .empty
  | flat b c l d => exact .flat (parse_flat w _ (f:=d) a st rs)
  | early b c f d ih =>
    exact .stop (ih _ _ a.1 st rs) ((duel_tag w ψ d a.1 _ _).trans a.2)
  | again b c f d n ih jh =>
    simp only [DuelLog.strokes,DuelLog.answers,List.cons_append,List.append_assoc]
    exact .next (ih _ _ a.1 _ _) ((duel_tag w ψ d a.1 _ _).trans a.2.1)
      (jh _ _ a.2.2 st rs)

theorem Duel.recover {q : Result (Pick)} (h : Duel w ψ st out₀ v s st₁ out₁ q) :
    ∃ g : DuelLog I X K, g.valid ∧ st = g.strokes ++ st₁ ∧ out₀ = g.answers ++ out₁ ∧
      q = duelMachine w ψ g v s := by
  induction h with
  | @same a b => exact ⟨.same a b,trivial,rfl,rfl,rfl⟩
  | @proxy a b u v i j _ _ _ _ _ _ _ h =>
    obtain ⟨d,x₀,rfl,rfl,rfl⟩ := h.recover
    exact ⟨.proxy a b u v i j d,x₀,rfl,rfl,rfl⟩
  | @empty a b => exact ⟨.empty a b,trivial,rfl,rfl,rfl⟩
  | @flat a b q _ _ _ _ _ _ _ h =>
    obtain ⟨d,x₀,rfl,rfl,rfl⟩ := h.recover
    exact ⟨.flat a b q d,x₀,rfl,rfl,rfl⟩
  | @stop a b f st rs m s s₁ r₁ t h j ih =>
    obtain ⟨d,u,rfl,rfl,rfl⟩ := ih
    exact ⟨.early a b f d,⟨u,(duel_tag w ψ d u _ _).symm.trans j⟩,rfl,rfl,rfl⟩
  | @next a b f st rs m s s₁ r₁ t s₂ r₂ v h j k ih jh =>
    obtain ⟨d,u,rfl,rfl,rfl⟩ := ih
    obtain ⟨n,x,rfl,rfl,rfl⟩ := jh
    refine ⟨.again a b f d n,⟨u,(duel_tag w ψ d u _ _).symm.trans j,x⟩,?_,?_,rfl⟩
    · simp only [DuelLog.strokes,List.cons_append,List.append_assoc]
    simp only [DuelLog.answers,List.append_assoc]

theorem Duel.unique {p q : Result (Pick)} (h : Duel w ψ st out₀ v s st₁ out₁ p)
    (e : Duel w ψ st out₀ v s st₂ out₂ q) : st₁ = st₂ ∧ out₁ = out₂ ∧ p = q := by
  obtain ⟨d,u,r,j,rfl⟩ := h.recover
  obtain ⟨a,b,k,l,rfl⟩ := e.recover
  obtain ⟨rfl,rfl,rfl⟩ := DuelLog.parse u b (r.symm.trans k) (j.symm.trans l)
  exact ⟨rfl,rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
