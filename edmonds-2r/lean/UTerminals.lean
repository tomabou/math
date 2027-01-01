import UMove
import UTinyNetwork
import UPad
import Layer

/-!
# Activation masks and admissible probes

The mask is tabulated once per round. A scan chooses the perturbation
by testing terminals only. No call to the inner solver occurs here.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
open Activation
variable {I F : Type} {q : ℕ}

abbrev LocalSolver (I : Type) := Network I → Mask I → Job (Option (I → Slot))

variable [Ix I]
namespace Job

def liveMask (r : Network I) (o : Bool) (S : Mask I) : Job (Mask I) :=
  tab fun i => do
    let a ← tinyLive r o i
    return S i && a

def terminals (r : Network I) (o : Bool) (S : Mask I) : Job Bool :=
  every fun i => do
    let a ← tinyLive r o i
    return !S i || a

def target (r : Network I) (o : Bool) (S : Mask I) : Job Bool := do
  let i ← terminals r false S
  let a ← terminals r true S
  return i && (!o || a)

def keeps (r u : Network I) (o : Bool) : Job Bool :=
  every fun i => do
    let old ← tinyLive r o i
    let new ← tinyLive u o i
    return !old || new

def retain (r u : Network I) : Job Bool := do
  let i ← keeps r u false
  let a ← keeps r u true
  return i && a

def probe (r : Network I) (o : Bool) (j : I) (k : Bool) (c : Slot) : Job (Network I) :=
  if o then do
    let w ← vscale c (fun i => r.coeff i (j,k))
    let v ← vadd r.inp w
    return {r with inp := v}
  else pure {r with out := r.coeff (j,k)}

def checkProbe (r : Network I) (o : Bool) (T : Mask I) (j : I) (k : Bool)
    (c : Slot) : Job (Option (Network I)) := do
  let a ← probe r o j k c
  let keep ← target a o T
  let ok ← nz c
  return if ok && keep then some a else none

def findProbe (r : Network I) (o : Bool) (T : Mask I) (j : I) (k : Bool)
    (G : Fin q → Slot) : Job (Network I) := do
  let result ← scan fun i => checkProbe r o T j k (G i)
  return result.getD r

end Job
def legalFee (N : ℕ) := 10^6 * (N+1)^4

variable [DecidableEq I] [Field F] [Height F] [DecidableEq F] {s t : Tape F}
    {p p' : Net I F} {r r' : Network I} {S T : Mask I} {o : Bool}
    {b b' L H K Y N : ℕ} {lower : LocalSolver I} {g : Fin q → F} {G : Fin q → Slot}

def AnswerOn (p : Net I F) (S : Mask I) (Y : ℕ) (s : Tape F)
    (a : Option (I → Slot)) : Prop :=
  match a with
  | none => ¬ p.N (inside S)
  | some v => ∃ x, s.Vec v x Y ∧ On (inside S) x ∧ p.ScalarTest x

def SolvesOn (s : Tape F) (lower : LocalSolver I) (o : Bool) (b Y K H : ℕ) : Prop :=
  ∀ t, s ≤ t → ∀ (r : Network I) (p : Net I F) (S : Mask I),
    t.Net r p b → p.Target o (inside S) → Checks t (lower r S) K H (AnswerOn p S Y)

omit [Ix I] in
theorem SolvesOn.use (h : SolvesOn s lower o b Y K H) (st : s ≤ t) :
    SolvesOn t lower o b Y K H := fun u tu => h u (st.trans tu)

namespace Checks
variable [Fintype I]

theorem liveMask (hp : s.Net r p b) (o : Bool) (S : Mask I) (H : ℕ) :
    Checks s (Job.liveMask r o S) (card I * 20 + 2) H
      (fun _ T => p.liveSet o (inside S) = inside T) := by
  unfold Job.liveMask
  refine (tab (c := 8) (P := fun i _ a => a = true ↔ p.liveSet o (inside S) i)
    (fun _ _ _ _ _ h => h) ?_).map ?_
  · intro i t st
    refine (tinyLive (hp.use st) o i H).bind' (d := 0) le_rfl le_rfl ?_
    intro _ _ a ha
    exact .done (by simp only [Net.liveSet,inside,Bool.and_eq_true,ha])
  · exact fun _ _ _ h => funext fun i => propext (h i).symm

private theorem neg_or {x y : Bool} {P Q : Prop} (hx : x = true ↔ P)
    (hy : y = true ↔ Q) : (!x || y) = true ↔ (P → Q) := by
  rw [← hx,← hy]
  cases x <;> cases y <;> simp

theorem terminals (hp : s.Net r p b) (o : Bool) (S : Mask I) (H : ℕ) :
    Checks s (Job.terminals r o S) (card I * 20 + 2) H
      (fun _ a => a = true ↔ ∀ i, inside S i → p.Live o i) := by
  unfold Job.terminals
  refine every (c := 8) ?_
  intro i t st
  refine (tinyLive (hp.use st) o i H).bind' (d := 0) le_rfl le_rfl ?_
  exact fun _ _ _ h => .done (neg_or Iff.rfl h)

theorem target (hp : s.Net r p b) (o : Bool) (S : Mask I) (H : ℕ) :
    Checks s (Job.target r o S) (card I * 40 + 4) H
      (fun _ a => a = true ↔ p.Target o (inside S)) := by
  unfold Job.target
  refine (terminals hp false S H).bind' (d := card I * 20 + 2) (by omega) le_rfl ?_
  intro t st i hi
  refine (terminals (hp.use st) true S H).bind' (d := 0) le_rfl le_rfl ?_
  intro _ _ a ha
  exact .done (by rw [Bool.and_eq_true]; exact and_congr hi (neg_or (x := o) Iff.rfl ha))

theorem keeps (hp : s.Net r p b) (hp' : s.Net r' p' b') (o : Bool) (H : ℕ) :
    Checks s (Job.keeps r r' o) (card I * 28 + 2) H
      (fun _ a => a = true ↔ ∀ i, p.Live o i → p'.Live o i) := by
  unfold Job.keeps
  refine every (c := 16) ?_
  intro i t st
  refine (tinyLive (hp.use st) o i H).bind' (d := 8) le_rfl le_rfl ?_
  intro u tu old ho
  refine (tinyLive (hp'.use (st.trans tu)) o i H).bind' (d := 0) le_rfl le_rfl ?_
  exact fun _ _ _ h => .done (neg_or ho h)

theorem retain (hp : s.Net r p b) (hp' : s.Net r' p' b') (H : ℕ) :
    Checks s (Job.retain r r') (card I * 56 + 4) H
      (fun _ a => a = true ↔ p.Retain p') := by
  unfold Job.retain
  refine (keeps hp hp' false H).bind' (d := card I * 28 + 2) (by omega) le_rfl ?_
  intro t st i hi
  refine (keeps (hp.use st) (hp'.use st) true H).bind' (d := 0) le_rfl le_rfl ?_
  exact fun _ _ _ ha => .done (by rw [Bool.and_eq_true]; exact and_congr hi ha)

theorem probe (hp : s.Net r p b) {a : Slot} {c : F} (hc : s.Val a c L)
    (o : Bool) (j : I) (k : Bool) :
    Checks s (Job.probe r o j k a) (100 * (card I+1)) (probeHt b L)
      (fun t u => t.Net u (p.probe o j k c) (probeHt b L)) := by
  have lb : b ≤ probeHt b L := by unfold probeHt; omega
  cases o
  · refine .done ⟨hp.coeff.mono lb,?_,hp.inp.mono lb⟩
    intro i
    cases k
    · exact (hp.coeff (j,false) i).mono lb
    · exact (hp.coeff (j,true) i).mono lb
  · have val : s.Vec (fun i => r.coeff i (j,k)) (entryV (p.C (coordV F (j,k)))) b :=
      fun i => hp.coeff i (j,k)
    simp only [Job.probe,if_true]
    refine (vscale hc val).bind' (d := card (I × Bool) * 18 + 2)
      (by rw [card_prod,card_bool]; omega) (by unfold probeHt; omega) ?_
    intro t st w hw
    refine (vadd (hp.inp.use st) hw).bind' (d := 0) le_rfl le_rfl ?_
    intro u tu v hv
    have hu := (hp.use (st.trans tu)).mono lb
    refine .done ⟨hu.coeff,hu.out,hv.congr ?_⟩
    funext i
    change entryV p.b i + c * entryV (p.C (coordV F (j,k))) i =
      entryV (p.b + c • p.C (coordV F (j,k))) i
    rw [entryV_add,entryV_smul]

def FoundProbe (p : Net I F) (o : Bool) (S : Mask I) (j : I) (k : Bool)
    (b L : ℕ) (t : Tape F) (u : Network I) : Prop :=
  ∃ c, t.Net u (p.probe o j k c) (probeHt b L) ∧ p.Legal o (inside S) j k c

theorem checkProbe (hp : s.Net r p b) (hm : p.liveSet o (inside S) = inside T)
    (j : I) (k : Bool) {a : Slot} {c : F} (hc : s.Val a c L) :
    Checks s (Job.checkProbe r o T j k a) (200 * (card I+1)) (probeHt b L)
      (fun t ans => match ans with
        | some u => FoundProbe p o S j k b L t u
        | none => ¬ p.Legal o (inside S) j k c) := by
  unfold Job.checkProbe
  refine (probe hp hc o j k).bind' (d := card I * 40 + 4 + 4) (by omega) le_rfl ?_
  intro t st pc hv
  refine (target hv o T _).bind' (d := 4) le_rfl le_rfl ?_
  intro u tu keep hk
  refine (nz (hc.use (st.trans tu)) _).bind' (d := 0) le_rfl le_rfl ?_
  intro v uv ok ho
  have eq : (ok && keep) = true ↔ p.Legal o (inside S) j k c := by
    rw [Bool.and_eq_true,Net.Legal,hm]
    exact and_congr ho hk
  split
  · rename_i h
    exact .done ⟨c,hv.use (tu.trans uv),eq.mp h⟩
  · rename_i h
    exact .done (mt eq.mpr h)

omit [DecidableEq I] [Ix I] in
theorem legalFee_bound (hn : card I ≤ N) (qbound : q ≤ 256*(N+1)^3) :
    card (Fin q) * (200 * (card I+1) + 12) + 2 ≤ legalFee N := by
  rw [card_fin]
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul qbound
    (show 200*(card I+1)+12 ≤ 200*(N+1)+12 by omega)) _)
  unfold legalFee
  ring_nf
  omega

theorem findProbe (hn : card I ≤ N) (hq : Net.gridLimit I < q) (qbound : q ≤ 256*(N+1)^3)
    (hp : s.Net r p b) (hg : s.Vec G g L) (ig : Function.Injective g)
    (ready : p.Ready o (inside S)) (hm : p.liveSet o (inside S) = inside T)
    (j : I) (k : Bool) :
    Checks s (Job.findProbe r o T j k G) (legalFee N) (probeHt b L)
      (FoundProbe p o S j k b L) := by
  unfold Job.findProbe
  refine (scan (P := FoundProbe p o S j k b L)
    (fail := fun i => ¬ p.Legal o (inside S) j k (g i))
    (f := fun i => Job.checkProbe r o T j k (G i))
    (fun i t st => (checkProbe (hp.use st) hm j k ((hg i).use st)).map (by rintro _ _ (_|_) h <;> exact h))).bind'
      (d := 0) (legalFee_bound hn qbound) le_rfl ?_
  rintro t _ (_|v) a
  · let f : Fin q ↪ F := ⟨g,ig⟩
    have big : Net.gridLimit I < (Finset.univ.map f).card := by simpa using hq
    obtain ⟨c,hc,h⟩ := Net.grid_legal big ready j k
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hc
    exact (a i h).elim
  · exact .done a
end Checks
end SymbolicRank.Uniform
