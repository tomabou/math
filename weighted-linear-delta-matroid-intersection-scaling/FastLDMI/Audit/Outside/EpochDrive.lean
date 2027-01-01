import FastLDMI.Audit.Outside.EpochRead

/-! The actual epoch replay, with a single request at the outlet.
Both the answer and the stage logs follow from the received messages.
No result bit, attempted stopping point or trace is guessed. -/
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

def Drive (r : LocalData I K) (M : I → I → K) :
    {P R : Type} → {τ : Tower I P R} → Script X K D W τ →
      (c : Lite.Hardware.Once.Pull.Stream P) → c.State → R → c.Trace →
      Bool → Result (c.Trace × Sheet τ) → Prop
  | _,_,_,.finish,c,s,_,a,b,z =>
    ∃ o f i, c.Step s o f i ∧ b = o.isSome ∧ z = ⟨(f a,()),i+offload⟩
  | _,_,_,.layer _ _ k d,c,s,t,a,b,y =>
    ∃ z, Drive r M d (channel r M k c) (s,t.1) t.2 (a,[],none) b z ∧
      y = ⟨(z.value.1.1,(z.value.1.2,z.value.2)),prepareStage+z.cost⟩

variable {d : Script X K D W τ} {s : c.State} {f : c.Trace → c.Trace}
    {v₁ u₁ : Bool} {z : Sheet τ} {i : ℕ}

theorem outlet (q : PhysicalLog r M d t xs win z) (h : Read c s xs win f i) (a : c.Trace) :
    Drive r M d c s t a win ⟨(f a,z),i+playbackPrice r M d z⟩ := by
  induction d generalizing win i with
  | finish =>
    obtain ⟨_,q⟩ := q
    cases z
    rw [Drive]
    cases q with
    | cold =>
      cases h with
      | cold e => exact ⟨_,_,_,e,rfl,rfl⟩
    | hot =>
      cases h with
      | cons e b =>
        cases b
        exact ⟨_,_,_,e,rfl,rfl⟩
  | layer u l k d ih =>
    cases t
    rw [PhysicalLog] at q
    obtain ⟨_,_,p,b⟩ := q
    obtain ⟨g,m,e⟩ := follow p h
    have t := ih b m (a,[],none)
    rw [e] at t
    rw [Drive]
    refine ⟨_,t,?_⟩
    simp only [playbackPrice,Prod.eta]
    congr 1
    omega

theorem unique {a : c.Trace} {z y : Result (c.Trace × Sheet τ)}
    (b : Lite.Hardware.Once.Pull.Fixed c)
    (h : Drive r M d c s t a v₁ z) (j : Drive r M d c s t a u₁ y) :
    v₁ = u₁ ∧ z = y := by
  induction d generalizing u₁ v₁ with
  | finish =>
    rw [Drive] at h j
    obtain ⟨_,_,_,t₀,rfl,rfl⟩ := h
    obtain ⟨_,_,_,t₁,rfl,rfl⟩ := j
    obtain ⟨rfl,rfl,rfl⟩ := b t₀ t₁
    exact ⟨rfl,rfl⟩
  | layer u l k d ih =>
    rw [Drive] at h j
    obtain ⟨_,t₀,rfl⟩ := h
    obtain ⟨_,t₁,rfl⟩ := j
    obtain ⟨rfl,rfl⟩ := ih (fixed b) t₀ t₁
    exact ⟨rfl,rfl⟩

def Run (r : LocalData I K) (M : I → I → K) (d : Script X K D W τ) (t : R)
    (xs : List P) (win : Bool) (z : Result (Sheet τ)) :=
  Drive r M d (input P) xs t () win ⟨((),z.value),z.cost⟩

theorem Run.unique {y z : Result (Sheet τ)}
    (h : Run r M d t xs v₁ z) (e : Run r M d t xs u₁ y) : v₁ = u₁ ∧ z = y := by
  obtain ⟨i,j⟩ := Demand.unique (fixed_input _) h e
  simp only [MM.Result.mk.injEq,Prod.mk.injEq] at j
  exact ⟨i,congrArg₂ MM.Result.mk j.1.2 j.2⟩

theorem served {z : Result (Sheet τ)}
    (h : ReplayOn r M d t xs win z) : Run r M d t xs win z := by
  have v := outlet h.1 (read_input xs win) ()
  rw [Nat.zero_add,←h.2] at v
  exact v

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
