import UTerminals

/-!
# Finding a strict decrease of the dormant set

The line scan runs only after the lower solver has found a witness.
Every successful trial retains both old endpoints of every block
and makes the requested terminal live.
-/
set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
open Activation
variable {I F : Type} [Ix I] [DecidableEq I] {q : ℕ}

inductive Stage (I : Type)
  | miss
  | hit (v : I → Slot)
  | grow (w : I → Slot)

namespace Job

def checkLine (r : Network I) (o : Bool) (j : I) (z : I → Slot) (c : Slot) :
    Job (Option (I → Slot)) := do
  let w ← vscale c z
  let result ← move r w
  match result with
  | none => return none
  | some (u,_) =>
    let keep ← retain r u
    let add ← tinyLive u o j
    return if keep && add then some w else none

def findLine (r : Network I) (o : Bool) (j : I) (z : I → Slot)
    (G : Fin q → Slot) : Job (I → Slot) := do
  let result ← scan fun i => checkLine r o j z (G i)
  return result.getD z

def tryTerminal (r : Network I) (o : Bool) (S T : Mask I) (G : Fin q → Slot)
    (lower : LocalSolver I) (i : I × Bool) : Job (Option (I → Slot)) :=
  if S i.1 && !T i.1 then do
    let probe ← findProbe r o T i.1 i.2 G
    let result ← lower probe T
    match result with
    | none => return none
    | some v =>
      let w ← findLine r o i.1 v G
      return some w
  else pure none

def round (r : Network I) (o : Bool) (S : Mask I) (G : Fin q → Slot)
    (lower : LocalSolver I) : Job (Stage I) := do
  let T ← liveMask r o S
  let a ← lower r T
  match a with
  | some v => return .hit v
  | none =>
    let d ← scan (tryTerminal r o S T G lower)
    return match d with | some w => .grow w | none => .miss

end Job

def trialFee (N : ℕ) := 2*10^6*(N+1)^3
def lineFee (N : ℕ) := 10^9*(N+1)^6
def terminalFee (N K : ℕ) := legalFee N + (K + lineFee N)
def roundFee (N K : ℕ) := N*20 + 2 + (K + (2*N*(terminalFee N K + 12) + 2))

namespace Checks
variable {N K H Y b L : ℕ}
theorem trialFee_bound {m : ℕ} (hn : m ≤ N) :
    m*18+2 + (moveFee N + (m*56+4+8)) ≤ trialFee N := by
  unfold trialFee moveFee
  ring_nf
  omega

theorem lineFee_bound (qbound : q ≤ 256*(N+1)^3) :
    card (Fin q) * (trialFee N + 12) + 2 ≤ lineFee N := by
  rw [card_fin]
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ qbound) _)
  unfold lineFee trialFee
  ring_nf
  omega

variable [Fintype I] [Field F] [Height F] [DecidableEq F] {s : Tape F}
  {p : Net I F} {r : Network I} {S T : Mask I} {o : Bool}
  {g : Fin q → F} {G : Fin q → Slot} {v : I → F} {z : I → Slot} {lower : LocalSolver I}

theorem checkLine (hn : card I ≤ N) (hp : s.Net r p b) (o : Bool) (j : I)
    (hv : s.Vec z v Y) {a : Slot} {c : F} (hc : s.Val a c L) :
    Checks s (Job.checkLine r o j z a) (trialFee N) (lineHt N b L Y)
      (fun t ans => match ans with
        | some w => t.Vec w (c • v) (width L Y) ∧ Pass p o j (c • v)
        | none => ¬ Pass p o j (c • v)) := by
  unfold Job.checkLine
  refine (vscale hc hv).bind' (trialFee_bound hn) (Nat.le_add_right _ _) ?_
  intro t st w hw
  have hb : b ≤ b + width L Y := Nat.le_add_right _ _
  have hy : width L Y ≤ b + width L Y := Nat.le_add_left _ _
  refine (move N hn ((hp.use st).mono hb) (hw.mono hy)).bind'
    (d := card I * 56 + 4 + 8) le_rfl (Nat.le_add_left _ _) ?_
  rintro u tu (_|⟨new,x⟩) res
  · exact .done (fun h => res h.1)
  obtain ⟨ok,hnew,_⟩ := res
  refine (retain (hp.use (st.trans tu)) hnew _).bind' (d := 8) le_rfl le_rfl ?_
  intro a' ua keep hk
  refine (tinyLive (hnew.use ua) o j _).bind' (d := 0) le_rfl le_rfl ?_
  intro d ad add ha
  split
  · rename_i yes
    obtain ⟨y,k⟩ := (Bool.and_eq_true _ _).mp yes
    exact .done ⟨hw.use (tu.trans (ua.trans ad)),ok,hk.mp y,ha.mp k⟩
  · rename_i no
    exact .done (fun h => no ((Bool.and_eq_true _ _).mpr ⟨hk.mpr h.2.1,ha.mpr h.2.2⟩))

def Gain (p : Net I F) (o : Bool) (S : Mask I) (L Y : ℕ)
    (t : Tape F) (z : I → Slot) : Prop :=
  ∃ w, t.Vec z w (width L Y) ∧ Progress p o (inside S) w

theorem findLine (hn : card I ≤ N) (hq : Net.gridLimit I < q) (qbound : q ≤ 256*(N+1)^3)
    (hp : s.Net r p b) (hg : s.Vec G g L) (ig : Function.Injective g)
    (ready : p.Ready o (inside S)) (zero : ¬ p.N (p.liveSet o (inside S)))
    {j : I} {k : Bool} (sj : inside S j) (absent : ¬ p.Live o j)
    {c : F} (nz : c ≠ 0) (hv : s.Vec z v Y)
    (hit : On (p.liveSet o (inside S)) v ∧ (p.probe o j k c).ScalarTest v) :
    Checks s (Job.findLine r o j z G) (lineFee N) (lineHt N b L Y)
      (Gain p o S L Y) := by
  unfold Job.findLine
  refine (scan (s := s) (P := Gain p o S L Y)
    (fail := fun i => ¬ Pass p o j (g i • v)) (c := trialFee N)
    (f := fun i => Job.checkLine r o j z (G i)) ?_).bind'
      (d := 0) (lineFee_bound qbound) le_rfl ?_
  · intro i t st
    refine (checkLine hn (hp.use st) o j (hv.use st) ((hg i).use st)).map ?_
    rintro u _ (_|w) a
    · exact a
    · exact ⟨_,a.1,progress ready zero sj absent (hit.1.smul _) a.2⟩
  · rintro t _ (_|w) a
    · let f : Fin q ↪ F := ⟨g,ig⟩
      have big : Net.gridLimit I < (Finset.univ.map f).card := by simpa using hq
      obtain ⟨d,hd,_,ok,_,keep,add,_⟩ := Net.grid_probe big zero absent nz hit.1 hit.2
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
      exact (a i ⟨ok,keep,add⟩).elim
    · exact .done a

theorem tryTerminal (hn : card I ≤ N) (hq : Net.gridLimit I < q) (qbound : q ≤ 256*(N+1)^3)
    (hp : s.Net r p b) (hg : s.Vec G g L) (ig : Function.Injective g)
    (ready : p.Ready o (inside S)) (hm : p.liveSet o (inside S) = inside T)
    (zero : ¬ p.N (p.liveSet o (inside S)))
    (sub : SolvesOn s lower o (probeHt b L) Y K H) (i : I × Bool) :
    Checks s (Job.tryTerminal r o S T G lower i) (terminalFee N K) (testHt N b L Y H)
      (fun t ans => match ans with
        | some w => Gain p o S L Y t w
        | none => Rejected p o (inside S) i) := by
  unfold Job.tryTerminal
  have cond : (S i.1 && !T i.1) = true ↔ inside S i.1 ∧ ¬ inside T i.1 := by
    simp [inside]
  split
  · rename_i yes
    obtain ⟨sj,notin⟩ := cond.mp yes
    rw [← hm] at notin
    have absent : ¬ p.Live o i.1 := fun l => notin ⟨sj,l⟩
    refine (findProbe hn hq qbound hp hg ig ready hm i.1 i.2).bind'
      (d := K + lineFee N) le_rfl (by unfold testHt; omega) ?_
    rintro t st u ⟨c,pc,legal⟩
    have ht : (p.probe o i.1 i.2 c).Target o (inside T) := by
      rw [← hm]; exact legal.2
    refine (sub t st _ _ T pc ht).bind' (d := lineFee N) le_rfl (by unfold testHt; omega) ?_
    rintro a ta (_|x) sol
    · refine .done ?_
      intro _ _ win
      apply sol
      rw [← hm]
      exact win _ legal.1
    obtain ⟨v,hv,on,test⟩ := sol
    rw [← hm] at on
    have sa := st.trans ta
    refine (findLine hn hq qbound (hp.use sa) (hg.use sa) ig ready zero sj absent
      (k := i.2) legal.1 hv ⟨on,test⟩).bind' (d := 0) le_rfl (by unfold testHt; omega) ?_
    exact fun _ _ _ gain => .done gain
  · rename_i no
    refine .done ?_
    intro sj absent _
    apply no
    exact cond.mpr ⟨sj,fun e => absent (show p.liveSet o (inside S) i.1 by rwa [hm]).2⟩

def RoundPost (p : Net I F) (o : Bool) (S : Mask I) (L Y : ℕ)
    (t : Tape F) (st : Stage I) : Prop :=
  match st with
  | .miss => ¬ p.N (inside S)
  | .hit v => AnswerOn p S Y t (some v)
  | .grow w => Gain p o S L Y t w

theorem round [Infinite F] (hn : card I ≤ N) (hq : Net.gridLimit I < q)
    (qbound : q ≤ 256*(N+1)^3)
    (hp : s.Net r p b) (hg : s.Vec G g L) (ig : Function.Injective g)
    (ready : p.Ready o (inside S)) (sub : SolvesOn s lower o (probeHt b L) Y K H) :
    Checks s (Job.round r o S G lower) (roundFee N K) (testHt N b L Y H)
      (RoundPost p o S L Y) := by
  unfold Job.round
  refine (liveMask hp o S _).bind' (d := K + (2*N*(terminalFee N K + 12) + 2))
    (by unfold roundFee; omega) le_rfl ?_
  intro t st T hm
  have target : p.Target o (inside T) := by rw [← hm]; exact Net.restricted_target ready
  have lb : b ≤ probeHt b L := by unfold probeHt; omega
  refine (sub t st _ _ T ((hp.use st).mono lb) target).bind'
    (d := 2*N*(terminalFee N K + 12) + 2) le_rfl (by unfold testHt; omega) ?_
  rintro u tu (_|v) a
  · have su := st.trans tu
    have zero : ¬ p.N (p.liveSet o (inside S)) := by rw [hm]; exact a
    have cost : card (I × Bool) * (terminalFee N K + 12) ≤ 2*N*(terminalFee N K + 12) :=
      Nat.mul_le_mul_right _ (by rw [card_prod,card_bool]; omega)
    refine (scan (s := u) (P := Gain p o S L Y) (fail := Rejected p o (inside S))
      (c := terminalFee N K) (f := Job.tryTerminal r o S T G lower) ?_).bind'
      (d := 0) (Nat.add_le_add_right cost 2) le_rfl ?_
    · intro i d ud
      have sd := su.trans ud
      refine (tryTerminal hn hq qbound (hp.use sd) (hg.use sd) ig ready hm zero
        (sub.use sd) i).map ?_
      rintro _ _ (_|_) e <;> exact e
    · rintro d _ (_|w) ans
      · refine .done ?_
        intro present
        obtain ⟨j,k,sj,nj,necessary⟩ := Net.probe_necessary present zero
        exact ans (j,k) sj nj necessary
      · exact .done ans
  · obtain ⟨x,hx,on,hit⟩ := a
    rw [← hm] at on
    exact .done ⟨x,hx,on.mono (fun _ h => h.1),hit⟩

end Checks
end SymbolicRank.Uniform
