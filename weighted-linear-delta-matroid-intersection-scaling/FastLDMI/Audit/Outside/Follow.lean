import FastLDMI.Audit.Outside.One

/-!
# From a complete line to the exact sequence of requests

A true line always ends in a final wire, so an ordinary request stream
can stop at that send without being told to halt ahead of time.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}

variable {c : Stream α.Wire} {s : c.State} {t : u.State} {f : c.Trace → c.Trace}
    {xs : List α.Wire} {ys : List β.Wire} {w : Bool} {j : ℕ} {z : Result (List u.Note)}

theorem follow (q : Line u M t xs ys w z) (h : Read c s xs w f j) :
    ∃ g : c.Trace × List u.Note → c.Trace × List u.Note,
      Read (through u M c) (s,t) ys w g (j+z.cost) ∧
        ∀ a, g (a,[]) = (f a,z.value) := by
  induction q generalizing s f j with
  | wait p =>
    cases h with
    | cold v => exact ⟨_,.cold (One.wait p v),fun _ => rfl⟩
  | @receive t t' x xs ys w d l p k r b a j' ih =>
    cases h with
    | @cons s x s' f k₀ xs w g m v h =>
      obtain ⟨i,u₀,e⟩ := ih h
      let bill := receiveCharge u t t' p k
      let fee := k₀+bill+(attach [] l).cost
      have y : Read (through u M c) (s,t) ys w (emit f l ∘ i) (fee+(m+r.cost)) :=
        before u₀ (ending j') (emit f l) fee fun o => One.take b v a o
      refine ⟨emit f l ∘ i,?_,?_⟩
      · have eq : fee+(m+r.cost) = k₀+m+(store l bill r).cost := by
          simp only [fee,store,(attach_spec r.value l).2]
          omega
        rw [eq] at y
        exact y
      intro b
      simp only [Function.comp_apply,e,emit,store]
  | @send t t' p xs ys w l a r b j' ih =>
    obtain ⟨i,u₀,e⟩ := ih h
    let bill := sendCharge u t t' p a
    let fee := bill+(attach [] l).cost
    have eq : fee+(j+r.cost) = j+(store l bill r).cost := by
      simp only [fee,store,(attach_spec r.value l).2]
      omega
    refine ⟨emit id l ∘ i,?_,?_⟩
    · change Read _ _ _ _ _ (j+(store l bill r).cost)
      rw [←eq]
      cases v : p.message with
      | none => exact before u₀ (ending j') _ _ fun o => One.skip b v o
      | some y => exact .cons (One.give b v) u₀
    intro v
    simp only [Function.comp_apply,e,emit,store,id_eq]
  | @hit t t' p y l a b v =>
    cases h
    refine ⟨emit id l,?_,fun _ => rfl⟩
    simp only [store,Nat.zero_add]
    exact Read.cons (c:=through u M c) (f:=emit id l) (g:=id)
      (One.give (c:=c) (s:=s) b v) .hot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once.Pull
