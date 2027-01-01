import FastLDMI.Audit.Outside.EpochStep

/-! Each incoming request runs the controller on the retained table.
The final output is the same event log used by the decoder, at exactly
the original control price. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
open Finset LDMI Micro Arms.Dag Spool Control
open Lite.Hardware.Once.Pull
open MM (Result)
noncomputable section
variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K}
    {p : Driver I P Q R} {t : R} {g : P → R} {e : Spool.Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R}
    {W : ℕ} {xs : List P} {ys : List Q} {win : Bool}
    {r : LocalData I K} {M : I → I → K} {c : Lite.Hardware.Once.Pull.Stream P}

variable {a : Spool.Bill I} {events : List (StageEvent I P Q R)} {last : Option R}
    {s : c.State} {f : c.Trace → c.Trace} {j : ℕ}

theorem need {g : P → R} (h : actual r M k t = .need g) :
    (poll r M k t).value = none ∧ g = fun x => (EpochAudit.load r M k t x).value := by
  unfold actual materialize at h
  dsimp only at h
  split at h
  · contradiction
  next e => exact ⟨e,(Act.need.inj h).symm⟩

theorem give {t' : R} (h : actual r M k t = .give e t') :
    (poll r M k t).value = some (e,t') := by
  unfold actual materialize at h
  dsimp only at h
  split at h
  · next v =>
      obtain ⟨rfl,rfl⟩ := Act.give.inj h
      exact v
  contradiction

theorem issue {A : Type} {z : Result A} {a : A} (e : z.value = a) :
    z = ⟨a,z.cost⟩ := by subst a;rfl

omit [Fintype I] [Fintype X] [LinearOrder X] [Field K] [DecidableEq K] in
theorem nonempty (q : Log p t xs ys win a events last) : ys = [] → win = false := by
  induction q with
  | wait => exact fun _ => rfl
  | receive _ _ ih => exact ih
  | send _ _ ih =>
    intro h
    exact ih (List.append_eq_nil_iff.mp h).2
  | hit => simp

theorem follow (q : Log (actual r M k) t xs ys win a events last) (h : Read c s xs win f j) :
    ∃ z : c.Trace × Events I P Q R → c.Trace × Events I P Q R,
      Read (channel r M k c) (s,t) ys win z (j+replayLine r M k (events,last)) ∧
        ∀ b, z (b,[],none) = (f b,events,last) := by
  induction q generalizing s f j with
  | wait p =>
    cases h with
    | cold v =>
      simp only [replayLine,List.map_nil,List.sum_nil,zero_add,finish]
      exact ⟨_,.cold (One.wait (issue (need p).1) v),fun _ => rfl⟩
  | @receive t t' x xs ys u d l o b a ih =>
    obtain ⟨p,rfl⟩ := need b
    cases h with
    | @cons s x s' f i xs win g m v h =>
      obtain ⟨z,u₀,e⟩ := ih h
      let fee := i+((poll r M k t).cost+(EpochAudit.load r M k t x).cost+inputThen)
      have y : Read (channel r M k c) (s,t) ys u (mark f (.receive t x) ∘ z)
          (fee+(m+replayLine r M k (l,o))) :=
        Lite.Hardware.Once.Pull.before u₀ (nonempty a) (mark f (.receive t x)) fee
          fun b => One.take (issue p) v rfl b
      refine ⟨mark f (.receive t x) ∘ z,?_,?_⟩
      · simp only [fee,replayLine,List.map_cons,List.sum_cons,meter] at y ⊢
        convert y using 1; omega
      intro b
      simp only [Function.comp_apply,e,mark]
  | @send t e t' xs ys u d l o b a ih =>
    obtain ⟨z,u₀,hz⟩ := ih h
    refine ⟨mark id (.send t e) ∘ z,?_,?_⟩
    · have b₀ := issue (give b)
      cases v : e.message with
      | none =>
        let fee := (poll r M k t).cost + outputThen + pass1
        have y : Read (channel r M k c) (s,t) ys u (mark id (.send t e) ∘ z)
            (fee+(j+replayLine r M k (l,o))) :=
          Lite.Hardware.Once.Pull.before u₀ (nonempty a) _ fee fun b => One.skip b₀ v b
        simp only [fee,replayLine,List.map_cons,List.sum_cons,meter,v,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte,Option.toList_none,List.nil_append] at y ⊢
        convert y using 1; omega
      | some y =>
        have e₀ := Read.cons (c:=channel r M k c) (One.give b₀ v) u₀
        simp only [replayLine,List.map_cons,List.sum_cons,meter,v,Option.isSome_some,↓reduceIte,
          Option.toList_some,List.cons_append,List.nil_append] at e₀ ⊢
        convert e₀ using 1; omega
    intro v
    simp only [Function.comp_apply,hz,mark,id_eq]
  | @hit t e t' y b v =>
    cases h
    refine ⟨mark id (.send t e),?_,fun _ => rfl⟩
    simp only [replayLine,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,meter,v,
      Option.isSome_some,↓reduceIte,finish,zero_add,add_zero]
    exact Read.cons (c:=channel r M k c) (f:=mark id (.send t e)) (g:=id)
      (k:=(poll r M k t).cost+outputThen+returnArgs 1) (m:=0)
      (One.give (c:=c) (s:=s) (issue (give b)) v) .hot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
