import FastLDMI.TrailPass.Runs

/-! Both directions for all executions including mismatched list shapes, without changing any domain condition. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}
variable [DecidableEq K]
variable [Fintype I] {h : ZeroOracle z} {o : Order I} {C : Dag.Board I K}
    {A L U J : Finset I} {φ ψ : I → I} {T : List (I × I)}
    {S : List (Script I K)} {i j : I} {P Q : Script I K}
    {x : Reply I K} {l : Log I K} {n : ℕ} {r : Parts I K}

theorem run_sound (p : Runs h o C A L φ U T S x l) :
    Pay.Walk o C A L φ U T S x (time o l) := by
  induction p with
  | @stop L φ U =>
    rw [time_record,(stop_exact h ..).1,(stop_exact h ..).2]
    exact .stop
  | @more L φ U i j T P S J ψ Q r x l v _ ih =>
    have probe := probe_cost v
    rw [step_time h o C A L]
    simp only [(resume_exact h ..).1,(enter_exact ..).1,
      (descend_exact h o C A L ..).1] at ih probe ⊢
    exact .more probe ih

theorem run_complete (h : ZeroOracle z) (p : Pay.Walk o C A L φ U T S x n) :
    ∃ l, Runs h o C A L φ U T S x l ∧ time o l = n := by
  induction p with
  | @stop L φ U =>
    refine ⟨record (stop h o A L φ U).events,?_,?_⟩
    · rw [← (stop_exact h ..).1]
      exact .stop
    rw [time_record,(stop_exact h ..).2]
  | @more L φ U i j P J ψ Q n T S x m v _ ih =>
    obtain ⟨r,g,z⟩ := probe_run v
    obtain ⟨l,e,d⟩ := ih
    have p := Runs.more (h:=h) (o:=o) (C:=C) (A:=A) (L:=L) (φ:=φ) (U:=U)
      (i:=i) (j:=j) (P:=P) (T:=T) (S:=S) (J:=J) (ψ:=ψ) (Q:=Q) (r:=r)
      (x:=x) (l:=l)
    have q := step_time h o C A L U φ i j T P S J ψ r x l
    rw [z,d] at q
    refine ⟨_,?_,q⟩
    simp only [(resume_exact h ..).1,(enter_exact ..).1,
      (descend_exact h o C A L ..).1] at p ⊢
    exact p g e

end
end FastLDMI.TrailPass

/-! Interpret the original service with chronological logs. The domain invariant is unchanged and no clock appears in the interpreter. -/

namespace FastLDMI.TrailPass
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps TrailSteps
open scoped FastLDMI.TrailSteps
noncomputable section

variable {I K : Type}
variable [LinearOrder I] [Field K] {z : K → Bool}
variable [DecidableEq K]
variable [Fintype I] {h : ZeroOracle z} {o : Order I} {C : Dag.Board I K}
    {A L U J : Finset I} {φ ψ : I → I} {T : List (I × I)}
    {S : List (Script I K)} {i j : I} {P Q : Script I K}
    {x : Reply I K} {l : Log I K} {n : ℕ} {r : Parts I K}

def generate (h : ZeroOracle z) (o : Order I) :
    Cull.Request I K → Reply I K → Log I K → Prop
  | (C,A,L,φ,U,T,S),y,r => A ⊆ L ∧ Runs h o C A L φ U T S y r

def direct (h : ZeroOracle z) (o : Order I) : Cull.Machine I K :=
  fun q x n => ∃ l, generate h o q x l ∧ time o l = n

theorem machine_iff (h : ZeroOracle z) (o : Order I) (q : Cull.Request I K)
    (x : Reply I K) (n : ℕ) :
    Cull.machine o q x n ↔ ∃ l, generate h o q x l ∧ time o l = n := by
  obtain ⟨C,A,L,φ,U,T,S⟩ := q
  constructor
  · rintro ⟨a,p⟩
    obtain ⟨l,e,t⟩ := run_complete h p
    exact ⟨l,⟨a,e⟩,t⟩
  rintro ⟨l,⟨a,e⟩,rfl⟩
  exact ⟨a,run_sound e⟩

theorem actual (h : ZeroOracle z) (o : Order I) :
    direct h o = Cull.machine o := by
  funext q x n
  exact propext (machine_iff h o q x n).symm

theorem standard_machine (o : Order I) :
    direct (K:=K) zero_ok o = Cull.machine o := actual zero_ok o

theorem bound (h : ZeroOracle z) (o : Order I) :
    Cull.Serves (direct h o) 300000 := by
  rw [actual]
  exact Cull.serves o

theorem deterministic {q : Cull.Request I K} {y : Reply I K} {m : Log I K}
    (p : generate h o q x l) (v : generate h o q y m) :
    x = y ∧ time o l = time o m :=
  Cull.machine_det o ((machine_iff h ..).mpr ⟨_,p,rfl⟩)
    ((machine_iff h ..).mpr ⟨_,v,rfl⟩)

end
end FastLDMI.TrailPass
