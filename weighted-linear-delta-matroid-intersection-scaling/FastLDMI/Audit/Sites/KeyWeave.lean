import FastLDMI.Audit.Sites.KeyBundle
import FastLDMI.Audit.Sites.KeyFinish
import FastLDMI.Audit.Sites.Weave

/-!
The base branch computes its singleton indicator once at construction.
The other branch traverses the child channels for the packed entries
and supplies their masks to the table of allowed columns. Both branches
use `finishKeys` to close over their own row and mask handles.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section
variable {N : List (Channel V K)} {M : Mask V} {D : Finset V}
    {bit : V → Bool} {u : V → V}

def prepareKeys : List (Channel V K) → Measured (List (TF.Entry V K) × ℕ)
  | [] => ⟨([],0),steps [.read,.jump]⟩
  | Z::N =>
    let y := prepareKeys N
    ⟨(⟨Z.o.pivot,Z.o.api⟩::y.result.1,Z.o.api.width+1+y.result.2),
      y.time + steps [.read,.jump,.read,.read,.read,.write,.write,.add,.add,.jump,.write]⟩

def stageKeys (N : List (Channel V K)) :=
  let z := prepareKeys N
  (⟨z.result,z.time+steps [.read,.jump,.read,.jump,.write,.read,.read,.write,.write,.write] +
    (z.result.2+1)*steps [.read,.jump,.read,.add,.read,.write,.write,.jump]⟩ :
    Measured (List (TF.Entry V K) × ℕ))

omit [DecidableEq V] [Field K] in
theorem prepareKeys_exact (N : List (Channel V K)) : prepareKeys N = prepare (bundles N) := by
  induction N with
  | nil => rfl
  | cons X N ih =>
    rw [prepareKeys,ih]
    rfl

omit [DecidableEq V] [Field K] in
theorem stageKeys_exact (N : List (Channel V K)) : stageKeys N = stage (bundles N) := by
  rw [stageKeys,prepareKeys_exact]; rfl

variable [DecidableEq K] {A : Label V K} {o : Extended.Reply V K}

def baseKeys (M : Mask V) (bit : V → Bool) (u : V → V)
    (A : Label V K) : Measured (Extended.Reply V K) :=
  let i := other A.rows A.pivot
  let k := blocked M bit u i
  let z := finishKeys M bit u A.site A.rows (TF.leaf A.site i) (fun _ => k.result)
  ⟨z.result,k.time + steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.write,.write,
      .write] + z.time⟩

theorem baseKeys_exact (a : M.Shows A.site.zone) (b : ∀ i, bit i = true ↔ i ∈ D)
    (u : V → V) : baseKeys M bit u A = baseRows A.rows A.site D u := by
  have p : ∀ i ∈ A.rows, i ∈ A.site.zone := fun _ h => List.mem_toFinset.mpr h
  simp only [baseKeys,blocked_exact _ _ a b,finishKeys_exact a b p]
  rfl

inductive WeaveKeys (M : Mask V) (bit : V → Bool) (B : Matrix V V K)
    (A : Label V K) (u : V → V) (N : List (Channel V K)) : Extended.Reply V K → ℕ → Prop
  | run {p n F a J b k r} :
      p = stageKeys N →
      n = p.result.2 →
      F = setupRows n B A.site p.result.1 →
      a = maskBits M bit u N n →
      Shield.Print (TF.standardOrder n) F.result.1 F.result.2 a.result J b k →
      r = finishKeys M bit u A.site A.rows (TF.joined p.result.1 (TF.standardOrder n) F.result.1 J) b →
      WeaveKeys M bit B A u N r.result (p.time+F.time+a.time+k+r.time)

theorem weaveKeys_iff (a : M.Shows A.site.zone) (b : ∀ i, bit i = true ↔ i ∈ D)
    (v : Channels N) :
    WeaveKeys M bit B A u N o m ↔ WeaveRows B A D u (bundles N) o m := by
  have p : ∀ i ∈ A.rows, i ∈ A.site.zone := fun _ h => List.mem_toFinset.mpr h
  constructor
  · intro q
    cases q with
    | run y e i t c r =>
      rw [stageKeys_exact] at y
      rw [maskBits_exact _ _ a b v] at t
      rw [finishKeys_exact a b p] at r
      exact .run y e i t c r
  intro q
  cases q with
  | run y e i t c r =>
    rw [← stageKeys_exact] at y
    rw [← maskBits_exact _ _ a b v] at t
    rw [← finishKeys_exact a b p] at r
    exact .run y e i t c r

end
end FastLDMI.Audit.Sites
