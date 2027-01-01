import FastLDMI.Audit.FixedFrames.Core

/-! Build the standard bank lengths from two counters. Return a five-slot
tagged reply. A miss uses null handles and never touches either mask. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 500000

namespace FastLDMI.FixedFrames
open LDMI Blocking MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]

/-- The five inputs for the pruning pass, including its transfer. -/
def pruneOps : List Op :=
  [.load .terminals, .load .pairs, .load .matrix, .load .live, .invoke .trim]

/-- Two lengths, the reserve 2i + 1, the extended paired length i + r,
the final width t + 2(i + r), and the offset of the first bank element. -/
def dimensions (c : Device T I) : ℕ × List Op :=
  let i := c.ii.len
  let t := c.tt.len
  let e := i + i
  let r := e + 1
  let s := i + r
  let b := s + s
  (t+b, [.load .pairs, .load .terminals, .plus i i, .plus e 1, .plus i r,
    .plus s s, .plus t b, .literal 0])

theorem dimensions_ok (c : Device T I) :
    (dimensions c).1 = (HI.Code.standard c.tt c.ii).axis.len := by
  simp only [dimensions, Axis.length_eq]
  have h := Fixed.bankSize_eq (T:=T) (I:=I)
  unfold Fixed.bankSize at h
  omega

theorem dimensions_count (c : Device T I) : (dimensions c).2.length = 8 := rfl

def launch : List Op :=
  [.store .terminals, .store .pairs, .store .bank, .load .trimmed, .invoke .shortest]

def inspect (a : Response T I K) : List Op :=
  [.load .victory, .branch a.isSome]

def miss : List Op :=
  [.literal 0, .write .found 0, .literal 0, .write .distance 0,
   .literal 0, .write .gain 0, .null, .store .outTerm, .null, .store .outPair]

def test (d w : ℕ) : List Op :=
  [.load .distance, .times d d, .le (d*d) w, .branch (decide (d*d ≤ w))]

def writes (d k : ℕ) : List Op :=
  [.write .found 1, .write .distance d, .write .gain k, .store .outTerm, .store .outPair]

/-- Only the short branch requests the frozen-region solver. -/
def finish (c : Device T I) (cap w : ℕ) :
    Response T I K → Trace T I K (Option (Fixed.Move T I))
  | none => ⟨none,steps miss⟩
  | some (v,F) =>
    let d := v.distance
    if d*d ≤ w then
      let b := issue c (.block cap d F)
      let k := b.value.2.2
      ⟨some ⟨⟨d,k⟩,b.value.1,b.value.2.1⟩,steps (test d w) ++ steps [.invoke .block] ++
        b.events ++ steps (writes d k)⟩
    else
      ⟨some ⟨⟨d,1⟩,v.terminals,v.pairs⟩,steps (test d w) ++ steps [.literal 1] ++
        steps (writes d 1)⟩

def search (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    Trace T I K (Option (Fixed.Move T I)) :=
  let x := issue c (.trim M live)
  let w := dimensions c
  let a := issue c (.shortest x.value)
  let y := finish c cap w.1 a.value
  ⟨y.value,steps pruneOps ++ x.events ++ steps w.2 ++ steps launch ++ a.events ++
    steps (inspect a.value) ++ y.events⟩

/-- Count direct instructions, excluding the delegated computations. -/
def own (l : List (Event T I K)) : ℕ :=
  (l.filterMap fun | .one i => some i | .call _ => none).length

theorem own_append (a b : List (Event T I K)) : own (a ++ b) = own a + own b := by
  simp only [own, List.filterMap_append, List.length_append]

theorem own_issue {A : Type} (c : Device T I) (j : Job T I K A) :
    own (issue c j).events = 0 := rfl

theorem own_steps (l : List Op) : own (T:=T) (I:=I) (K:=K) (steps l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (own (T:=T) (I:=I) (K:=K) (steps l)) + 1 = l.length + 1
    rw [ih]

theorem finish_count (c : Device T I) (cap w : ℕ) (a : Response T I K) :
    own (finish c cap w a).events = 10 := by
  rcases a with _|⟨v,F⟩
  · rfl
  · dsimp only [finish]
    split <;> simp only [own_append,own_steps,own_issue] <;> rfl

theorem search_count (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    own (search c M live cap).events = 30 := by
  simp only [search, own_append, own_steps, own_issue, finish_count]
  rfl

private theorem charge_block (p b : ℕ) : p + (4+1+b+5) = p+10+b := by omega

private theorem charge_search (p q : ℕ) : 5+p+8+5+q+2+10 = p+q+30 := by omega

private theorem finish_exact (c : Device T I) (cap p : ℕ) (a : Response T I K) :
    let z := HI.Code.standard c.tt c.ii
    let y := finish c cap z.axis.len a
    (⟨y.value,p+bill c y.events⟩ : Result (Option (Fixed.Move T I))) =
      match a with
      | none => ⟨none,p+10⟩
      | some (v,F) =>
        if v.distance * v.distance ≤ z.axis.len then
          let b := Regions.block z.axis c.tt c.ii z.reserve 0 c.g.thin cap v.distance F
          ⟨some ⟨⟨v.distance,b.value.2.2⟩,b.value.1,b.value.2.1⟩,p+10+b.cost⟩
        else ⟨some ⟨⟨v.distance,1⟩,v.terminals,v.pairs⟩,p+10⟩ := by
  rcases a with _|⟨v,F⟩
  · simp only [finish, bill_steps]; rfl
  · dsimp only [finish]
    split
    · simp only [bill_append,bill_steps,bill_issue,issue_val,dispatch,
        test,writes,List.length_cons,List.length_nil]
      exact congrArg (Result.mk _) (charge_block p _)
    · simp only [bill_append,bill_steps]; rfl

theorem search_ok (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    (search c M live cap).result c = Fixed.search c.g c.tt c.ii M live cap := by
  simp only [Trace.result, search, bill_append, bill_steps, bill_issue, dimensions_ok,
    issue_val,dispatch,fire,finish_exact, Fixed.search, pruneOps, dimensions_count, launch,
    inspect, List.length_cons, List.length_nil]
  rw [charge_search]
  cases (HI.Code.standard c.tt c.ii).shortest (Fixed.materialize c.tt c.ii M live).value with
  | none => rfl
  | some a => cases a; rfl


end
end FastLDMI.FixedFrames
