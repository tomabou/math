import FastLDMI.Blocking.Pipe.Scalar.LayerRun

/-! Branches depend only on the tag of a reply already returned by a
child. The abstract winning test on a nested log need never be computed. -/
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

variable {T L U : Finset I} {a b i j : X} {ord : I → X} {h : ForkData I X K}
    {A : I → I → K} {m : Memo X I K} {y : Choice I X K}

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] in
theorem attach_bit (a b : X) (y : Choice I X K) :
    wins (Choice.attach a b y).2 = wins y.2 := by
  obtain ⟨m,t⟩ := y
  cases t <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] in
theorem seal_bit (T : Finset I) (ψ : I → I) (a b : X) (s : Si) (y : Choice I X K) :
    wins (Choice.seal T ψ a b s y).2 = wins y.2 := by
  rw [Choice.seal,attach_bit]
  dsimp only
  cases y.2 <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] [LinearOrder X] in
theorem lift_bit (h : Fd) (A : I → I → K) (T L : Finset I) (ψ : I → I) (y : Choice I X K) :
    wins (h.lift A T L ψ y).2 = wins y.2 := by
  obtain ⟨m,t⟩ := y
  cases t <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] in
theorem unwind_bit (h : Fd) (L : Finset I) (s : Si) (U : Finset I) (y : Choice I X K) :
    wins (h.unwind L s U y).2 = wins y.2 := by
  simp only [ForkData.unwind]
  split <;> simp only [attach_bit] <;> cases h.kind <;> cases y.2 <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] in
theorem attach_path (a b c : X) (v : PathLog.Outcome I X K) :
    (PathLog.attach a b c v).2.isSome = v.2.isSome := by
  obtain ⟨m,t⟩ := v
  cases t <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] [LinearOrder I] [LinearOrder X] in
theorem wrap_path (m : Memo X I K) (a : X) (L : Finset I) (x : I → K) (p : Option Pn) :
    (wrap m L a x p).isSome = p.isSome := by cases p <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] [LinearOrder I] [LinearOrder X] in
theorem path_bit (a : X) (v : PathLog.Outcome I X K) :
    wins (Choice.path a v).2 = v.2.isSome := by
  simp only [Choice.path]
  cases v.2 <;> rfl

omit [Fintype I] [Fintype X] [Field K] [DecidableEq K] [LinearOrder X] in
theorem flat_bit (a : X) (s : Si) (q : Option (X × (I → K))) (v : PathLog.Outcome I X K) :
    wins (Choice.flat a s q v).2 = v.2.isSome := by
  simp only [Choice.flat]
  split <;> cases v.2 <;> rfl

omit [Fintype I] in
theorem flat_shape (h : f.valid) (m : Memo X I K) (ord : I → X) (L : Finset I) :
    (f.eval L ord m).2.isSome = f.won := by
  cases f with
  | stop => rfl
  | lift a b e x z d =>
    simp only [FlatLog.eval,attach_path,PathLog.submit,FlatLog.won]
    exact PathLog.shape d h _ _

omit [Fintype I] in
theorem shape (a : g.valid) (m : Memo X I K) (ord : I → X) (T L : Finset I)
    (A : I → I → K) (ψ : I → I) (s : Si) :
    wins (g.eval A T L ord ψ m s).2 = g.won := by
  induction g generalizing m s with
  | same | empty => simp only [DuelLog.eval,seal_bit];rfl
  | proxy b c u v i j d =>
    simp only [DuelLog.eval,seal_bit,path_bit,PathLog.relay,wrap_path,PathLog.submit,attach_path]
    exact PathLog.shape d a _ _
  | flat b c u d =>
    simp only [DuelLog.eval,seal_bit,flat_bit]
    exact flat_shape (f:=d) a _ _ _
  | early b c f d ih =>
    simp only [DuelLog.eval,seal_bit,lift_bit]
    exact (ih a.1 _ _).trans a.2
  | again b c f d n ih jh =>
    simp only [DuelLog.eval,seal_bit,unwind_bit]
    exact jh a.2.2 _ _

theorem duel_tag (w : Zone I X K) (ψ : I → I) (g : DuelLog I X K) (h : g.valid)
    (v : Bk) (s : Si) :
    wins (duelMachine w ψ g v s).value.2 = g.won := by
  have t := congrArg (fun q => wins q.2) (duelMachine_value w ψ g v s)
  exact t.trans (shape h _ _ _ _ _ _ _)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
