import FastLDMI.Main
import FastLDMI.Execution.Recording.Execute

/-!
# Direct principal-minor formulation of D25W

This corollary states the optimization test using Mathlib submatrices
and the cost using a sum of charges on the observable operation list.
The oracle is used only for zero tests. All sets in a returned answer
are finite masks on the indicated public or private coordinates.
-/

namespace FastLDMI
open scoped symmDiff
open Global.Program

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 300000

/-- The principal determinant on exactly the rows and columns in S. -/
noncomputable def minor {K I : Type} [Field K] [DecidableEq I] (A : Matrix I I K) (S : Finset I) : K :=
  (A.submatrix (fun i : S => i.1) (fun i : S => i.1)).det

/-- The public statement with no shorthand for the feasibility test,
failure case, objective, maximum weight, or time summation. -/
theorem explicit_D25W (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ∀ x, z x = true ↔ x = 0)
      (n x y : ℕ)
      (A : Matrix (Fin n ⊕ Fin x) (Fin n ⊕ Fin x) K)
      (B : Matrix (Fin n ⊕ Fin y) (Fin n ⊕ Fin y) K)
      (T : Finset (Fin n ⊕ Fin x)) (U : Finset (Fin n ⊕ Fin y)) (w : Fin n → ℤ),
      (∀ i j, A i j = -A j i) → (∀ i j, B i j = -B j i) →
      let J : IntegerInput n x y K := ⟨A,T,B,U,w⟩
      let can := fun (F : Finset (Fin n)) (X : Finset (Fin x)) (Y : Finset (Fin y)) =>
        minor A (F.disjSum X ∆ T) ≠ 0 ∧ minor B (F.disjSum Y ∆ U) ≠ 0
      (∃! p : Option (Finset (Fin n) × Finset (Fin x) × Finset (Fin y)) ×
          ExecutionLog a test n x y, Evaluates a test J p.1 p.2) ∧
      ∀ s l, Evaluates a test J s l →
        (s = none ↔ ¬ ∃ F X Y, can F X Y) ∧
        (∀ F X Y, s = some (F,X,Y) → can F X Y ∧
          ∀ D H G, can D H G → (∑ i ∈ D, w i) ≤ ∑ i ∈ F, w i) ∧
        l.Accounted J ∧
        Audit.Mass.fixed J l (Audit.Mass.allowance C ε (n+x+y+1) (maxWeight J)) ∧
        Movement.Bounded a test J s l C ε ∧
        Gate.Guaranteed a test J s l C ε ∧
        Recording.Detailed a test J s l ∧ Saved.Evidence a test J s l ∧ Roster.Ledger a test J s l ∧
        Console.Detailed a test J s l ∧ Wires.Driven a test J s l ∧ Addressed a test l ∧
        (∃ q, Operates a test J s q ∧
          (l.operations.map CallTree.Piece.ticks).sum = operationCount a test q) ∧
        (∃ t, Instructions a test l t) ∧
        (∀ t, Instructions a test l t →
          (l.operations.map CallTree.Piece.ticks).sum =
            (Subcalls.directSteps t).length +
              ((Subcalls.expressions t).map (fun p => p.2.time)).sum ∧
          (∀ u ∈ t, 0 < u.ticks) ∧
          t.length ≤ (l.operations.map CallTree.Piece.ticks).sum) ∧
        Executes a test J s (l.operations.map CallTree.Piece.ticks).sum ∧
        (((l.operations.map CallTree.Piece.ticks).sum : ℕ) : ℝ) ≤
          C * ((1 + n + x + y : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + ((Finset.univ.sup fun i => (w i).natAbs : ℕ) : ℝ)) := by
  obtain ⟨a,C,p,v,h⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,p,v,?_⟩
  intro K _ z test n x y A B T U w left right
  let J : IntegerInput n x y K := ⟨A,T,B,U,w⟩
  obtain ⟨one,clock,program,_,_,instructions,valid⟩ := h K z test n x y J ⟨left,right⟩
  refine ⟨one,?_⟩
  intro s l e
  obtain ⟨ok,account,bound⟩ := valid s l e
  obtain ⟨boundPrices,motion,steps,detail,evd,led,gen,wire,names,_,has,formula⟩ := instructions s l e
  have runs := (clock s l.cost).mpr ⟨l,e,rfl⟩
  refine ⟨?_,?_,account,boundPrices,motion,steps,detail,evd,led,gen,wire,names,(program s _).mp runs,has,formula,runs,?_⟩
  · cases s with
    | none =>
      exact ⟨fun _ h => by
        obtain ⟨F,X,Y,t⟩ := h
        exact ok ⟨(F,X,Y),t⟩,fun _ => rfl⟩
    | some v =>
      exact ⟨(fun hnone => by cases hnone), fun h => (h ⟨v.1,v.2.1,v.2.2,ok.1⟩).elim⟩
  · intro F X Y eq
    subst s
    exact ⟨ok.1,fun D H G u => ok.2 (D,H,G) u⟩
  · rw [show 1 + n + x + y = n+x+y+1 by omega]
    exact bound

/-- The same bound directly on the per-instruction charges of a program
given by a finite tree of integer literals. The observation does not enter
the running program as input. -/
theorem written_D25W (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Recording.Source, ∃ C : ℝ, 0 < C ∧
      (∃! a : IntegerAlgorithm, Recording.load p = some a.val) ∧
      (∀ a : IntegerAlgorithm, Recording.load p = some a.val → Audit.LiveTables.Installed a.val) ∧
      ∀ (K : Type) [Field K] (z : K → Bool) (test : LDMI.ZeroOracle z)
        (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
        (∃! o : LDMI.Result n x y × List ℕ,
          ∃ w : List (Recording.Datum K), Recording.Executes p test J o.1 w o.2) ∧
        ∀ s w l, Recording.Executes p test J s w l →
          IntegerSpec J s ∧ w.length = l.length ∧ (∀ k ∈ l, 0 < k) ∧
          (l.sum : ℝ) ≤ C * ((1 + n + x + y : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,pos,ok,g⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨Recording.source a,C,pos,Recording.recovered a,?_,?_⟩
  · intro b e
    have h : b = a := Recording.single e (Recording.loaded a)
    rw [h]
    exact ok
  intro K _ z test n x y J sk
  obtain ⟨one,_,_,_,_,info,valid⟩ := g K z test n x y J sk
  obtain ⟨o,h⟩ := one.exists
  have d := (info _ _ h).2.2.2.1
  refine ⟨Recording.answer (Recording.loaded a) d,?_⟩
  intro t w l u
  obtain ⟨eq,c,b,f,_⟩ := Recording.match_log (Recording.loaded a) d u
  obtain ⟨spec,_,bound⟩ := valid _ _ h
  rw [eq,c,show 1+n+x+y = n+x+y+1 by omega]
  exact ⟨spec,b,f,bound⟩

/-- The fine-grained trial and price interpreter, at the same exponent.
Each entry supplies both a value or a control instruction and a charge.
All of its operands come from the unique transcript. -/
theorem replayed_D25W (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : LDMI.ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × List Subcalls.Token, Movement.Runs a test J o.1 o.2) ∧
      ∀ s l, Movement.Runs a test J s l →
        IntegerSpec J s ∧ (∀ u ∈ l, 0 < u.ticks) ∧
        l.length ≤ (l.map Subcalls.Token.ticks).sum ∧
        (((l.map Subcalls.Token.ticks).sum : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,p,v,h⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,p,v,?_⟩
  intro K _ z test n x y J sk
  obtain ⟨one,_,_,_,_,meter,_⟩ := h K z test n x y J sk
  obtain ⟨⟨s,r⟩,e,_⟩ := one
  have b := (meter s r e).2.1
  refine ⟨b.unique,?_⟩
  intro t l hl
  obtain ⟨ok,bd⟩ := b.correct t l hl
  obtain ⟨_,positive,floor,_⟩ := b.guarantee t l hl
  exact ⟨ok,positive,floor,bd⟩

/-- A direct bound on the sum of prices of the expanded instructions.
The setup for each batch is followed by the exact ordered pairs of
preparation and solution phases. These two composite opcodes have
been eliminated from the returned code. -/
theorem instructions_D25W (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : LDMI.ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × List (ServiceSteps.Detail n x y K),
        ServiceSteps.Performs a test J o.1 o.2) ∧
      ∀ s l, ServiceSteps.Performs a test J s l →
        IntegerSpec J s ∧
        (∀ v ∈ ServiceSteps.code l, ServiceSteps.lowered v = true) ∧
        (∀ u ∈ l, 0 < ServiceSteps.unitCost a test n x y u) ∧
        (∀ w, List.Sublist w l → w ≠ l →
          ServiceSteps.bill a test n x y (ServiceSteps.code w) <
            ServiceSteps.bill a test n x y (ServiceSteps.code l)) ∧
        ((((ServiceSteps.code l).map (ServiceSteps.fee a test n x y)).sum : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,p,v,h⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,p,v,?_⟩
  intro K _ z test n x y J sk
  obtain ⟨one,_,_,_,_,meter,_⟩ := h K z test n x y J sk
  obtain ⟨⟨s,r⟩,e,_⟩ := one
  have b := (meter s r e).2.2.1
  refine ⟨b.deterministic,?_⟩
  intro t l hl
  obtain ⟨ok,fine,positive,strict,_,bd⟩ := b.correct t l hl
  exact ⟨ok,fine,positive,strict,bd⟩

/-- Costs of a flat list of instructions, including the prices returned
by the actual named procedures. The literal scalar instructions are each
charged one unit. The algorithm, positive constant and tables are fixed
before choosing the field or the input. -/
theorem unit_cost_D25W (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : LDMI.ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × List (ServiceSteps.Op n x y K),
        ServiceSteps.Emits a test J o.1 o.2) ∧
      ∀ s w, ServiceSteps.Emits a test J s w →
        IntegerSpec J s ∧
        Gate.Authentic a test n x y w ∧ Gate.Processed a test n x y w ∧
        (∀ v ∈ w, 0 < ServiceSteps.fee a test n x y v) ∧
        (∀ v, List.Sublist v w → v ≠ w →
          ServiceSteps.bill a test n x y v < ServiceSteps.bill a test n x y w) ∧
        w.length ≤ ServiceSteps.bill a test n x y w ∧
        (w.map (ServiceSteps.fee a test n x y)).sum =
          (ServiceSteps.primitives w).length +
          ((ServiceSteps.invocations w).map
            (fun k => (ServiceSteps.method a test n x y k).2.cost)).sum ∧
        (((w.map (ServiceSteps.fee a test n x y)).sum : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,p,v,h⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,p,v,?_⟩
  intro K _ z test n x y J sk
  obtain ⟨one,_,_,_,_,meter,_⟩ := h K z test n x y J sk
  obtain ⟨⟨s,r⟩,e,_⟩ := one
  have b := (meter s r e).2.2.1
  refine ⟨b.flat,?_⟩
  intro t w g
  have m := b.specification t w g
  exact ⟨m.correct,b.finite t w g,b.evaluated t w g,m.positive,m.strict,m.floor,m.exact,m.bound⟩

/-- Input-driven scalar events and actual procedure responses. Cost is
the sum over the resulting sequence, including each response's own clock. -/
theorem answered_D25W (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : LDMI.ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × List (Gate.Line n x y K),
        Gate.Finishes a test J o.1 o.2) ∧
      ∀ s v, Gate.Finishes a test J s v →
        IntegerSpec J s ∧
        (∀ i ∈ v, 0 < ChargePairs.ticks i) ∧
        (∀ u, List.Sublist u v → u ≠ v →
          (u.map ChargePairs.ticks).sum < (v.map ChargePairs.ticks).sum) ∧
        (v.map ChargePairs.ticks).sum = (v.filterMap ChargePairs.scalar).length +
          ((v.filterMap ChargePairs.calls).map (fun k => k.2.2.cost)).sum ∧
        (((v.map ChargePairs.ticks).sum : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,p,v,h⟩ := weighted_linear_delta_matroid_intersection ε hε
  refine ⟨a,C,p,v,?_⟩
  intro K _ z test n x y J sk
  obtain ⟨one,_,_,_,_,meter,_⟩ := h K z test n x y J sk
  obtain ⟨⟨s,r⟩,e,_⟩ := one
  have b := (meter s r e).2.2.1
  refine ⟨b.complete,?_⟩
  intro t w g
  have m := b.trace t w g
  exact ⟨m.correct,m.positive,m.strict,m.total,m.bound⟩

end FastLDMI
