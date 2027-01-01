import REntry
import RCost
import Uniform
import UGcd

/-!
# From matching commands to one fully costed execution

The first-order command returns a word containing the rank and three
arrays. A finite run with valid field addresses and legal divisions
produces exactly that word and the final scalar tape. Its arithmetic
events and its control overhead are bounds on this same run.

The public execution uses the constant zero height instrument. Rational
size bounds apply to its actual sequence of gates and its final tape.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

variable {A F : Type} {R : Image A} {a : Job A} {b : Job Word}

/-- Bisimulation preserves finite computations and all their operation counts. -/
theorem Same.stops [Field F] [DecidableEq F] {s t : Tape F} {x : A} {e : Events}
    (h : Same R a b) (fin : Stops a s t x e) :
    ∃ d, Stops b s t d e ∧ R x d := by
  induction fin generalizing b with
  | done =>
    cases h with
    | ret ok => exact ⟨_,.done ..,ok⟩
  | gate ha hb nz _ ih =>
    cases h with
    | gate go =>
      obtain ⟨d,run,ok⟩ := ih (go _)
      exact ⟨d,.gate ha hb nz run,ok⟩
  | test ha _ ih =>
    cases h with
    | test go =>
      obtain ⟨d,run,ok⟩ := ih (go _)
      exact ⟨d,.test ha run,ok⟩
  | advance _ ih =>
    cases h with
    | advance go =>
      obtain ⟨d,run,ok⟩ := ih (go ())
      exact ⟨d,.advance run,ok⟩

theorem Same.bits {s : Tape ℚ} {D : ℕ} (h : Same R a b) (safe : a.BitSafe s D) :
    b.BitSafe s D := by
  induction h generalizing s with
  | ret => trivial
  | gate _ ih =>
    rw [Job.BitSafe] at safe ⊢
    exact ⟨safe.1,safe.2.1,safe.2.2.1,ih _ safe.2.2.2⟩
  | test _ ih =>
    rw [Job.BitSafe] at safe ⊢
    exact ⟨safe.1,safe.2.1,ih _ safe.2.2⟩
  | advance _ ih =>
    rw [Job.BitSafe] at safe ⊢
    exact ih () safe

/-- There is no size or height oracle in the calling convention. -/
def Cmd.run [Field F] [DecidableEq F] (c : Cmd) (env : Word) (s : Tape F) : Outcome F Word :=
  letI := trivialHeight F
  c.exec env s

/-- All observations refer to the same execution. The first bound counts
every instruction. The event weight is the part charged on the scalar tape
and at loop visits, before the administrative operations are counted. -/
def Finishes [Field F] [DecidableEq F] (c : Cmd) (env : Word) (s : Tape F) (B : ℕ)
    (P : Word → Prop) : Prop :=
  let out := c.run env s
  out.safe ∧ out.cost ≤ c.factor * (B+1) ∧ P out.val ∧
    ∃ e, Stops (c.erase env) s out.tape out.val e ∧ e.weight ≤ B ∧ e.weight ≤ out.cost ∧
      out.tape.data.size = s.data.size + e.gates

/-- A matching job determines a finite execution, its cost
and its certificate, without assuming the answer or any success branch. -/
theorem Same.finishes [Field F] [DecidableEq F] {s : Tape F} {c : Cmd} {env : Word}
    {B : ℕ} {P : A → Prop} (h : Same R a (c.erase env)) (v : Verified a s B P) :
    Finishes c env s B (fun d => ∃ x, R x d ∧ P x) := by
  letI := trivialHeight F
  obtain ⟨t,x,e,fin,le,sz,ok⟩ := v
  obtain ⟨d,stop,rep⟩ := h.stops fin
  obtain ⟨val,tape,cost,safe,_⟩ := stop.agrees
  obtain ⟨a₀,a₁,a₂,_,a₄,a₅⟩ := c.exec_spec env s
  have val' : (c.run env s).val = d := a₀.trans val
  have tape' : (c.run env s).tape = t := a₁.trans tape
  have hc : (c.run env s).cost ≤ c.factor * (B+1) :=
    a₅.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (cost.le.trans le) 1))
  refine ⟨a₂.mpr safe,hc,⟨x,?_,ok⟩,e,?_,le,cost.ge.trans a₄,?_⟩
  · rw [val']
    exact rep
  · rw [val',tape']
    exact stop
  · rw [tape']
    exact sz

/-- Maximum length of the reduced rational in each actual tape cell,
together with bounds for the integer operations inside every gate. -/
structure SmallRationals (c : Cmd) (env : Word) (s : Tape ℚ) (D : ℕ) : Prop where
  gates : (c.erase env).BitSafe s D
  cells : ∀ i : Fin (c.run env s).tape.data.size,
    ratBinarySize (c.run env s).tape.data[i.val] ≤ 2*D+3
  rounds : (c.erase env).divisions s ≤
    ((c.run env s).tape.data.size - s.data.size) * (4*D+1)

theorem Same.rat {c : Cmd} {env : Word} {s : Tape ℚ} {B D : ℕ} {P : A → Prop}
    (h : Same R a (c.erase env)) (v : Verified a s B P) (sizes : RatSizes a s D) :
    SmallRationals c env s D := by
  obtain ⟨t,x,e,fin,_⟩ := v
  have eq := fin.agrees.2.1
  obtain ⟨d,stop,_⟩ := h.stops fin
  have sameTape : (c.run env s).tape = (a.run s).tape := by
    letI := trivialHeight ℚ
    exact (c.exec_spec env s).2.1.trans (stop.agrees.2.1.trans eq.symm)
  have bits := h.bits sizes.1
  refine ⟨bits,?_,?_⟩
  · exact (congrArg (fun q : Tape ℚ => ∀ i : Fin q.data.size,
      ratBinarySize q.data[i.val] ≤ 2*D+3) sameTape).mpr sizes.2
  · rw [sameTape,eq,stop.agrees.2.2.2.2,Nat.add_sub_cancel_left]
    exact stop.divisions bits

end SymbolicRank.Indexed
