import FastLDMI.Audit.FixedFrames.Shell

/-! Metadata. Put the row read in the very callback which consumes the row.
This refines the additive seven-pass count in Print.typeset. The eighth
callback already contains its read.  All passes cover padding. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace FastLDMI.FixedFrames.ShellCode
open LDMI Blocking Blocking.Regions HI HI.Frozen MM Blocking.Emit
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] [DecidableEq K] {w m : ℕ}

namespace Rows

inductive Read where
  | fetchHandle | dereference (index : ℕ) | passRow

def readAt {n : ℕ} (i : Fin n) : List Read :=
  [.fetchHandle,.dereference i.val,.passRow]

def fetch {X A : Type} {n : ℕ} (p : Fin n → X) (f : X → Result A)
    (i : Fin n) : Result A :=
  let v := f (p i)
  ⟨v.value,(readAt i).length + v.cost⟩

def fillRows {X A : Type} {n : ℕ} (b : Bound n) (p : Fin n → X) (f : X → Result A) :=
  tabulate b (fetch p f)

private theorem visits_rows {n : ℕ} (t : Fin n → ℕ) (L : List (Fin n)) :
    visits (fun i => (readAt i).length + t i) L = visits t L + L.length*3 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [visits, ih]
    simp only [readAt, List.length_cons, List.length_nil]
    omega

theorem fillRows_exact {X A : Type} {n : ℕ} (b : Bound n)
    (p : Fin n → X) (f : X → Result A) :
    fillRows b p f =
      let v := tabulate b (fun i => f (p i))
      ⟨v.value,v.cost+n*3⟩ := by
  rw [b.eq_given]
  simp only [fillRows,tabulate,vec_get,fetch,visits_rows,List.length_finRange,Nat.add_assoc]

def resultSlots : List Port :=
  [.mate,.price,.label,.source,.member,.items,.words,.exit,.out]

def typeset (e : V T I R ≃ Fin w) (s : RackImage T I R K m) (D h : ℤ)
    (p : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R)) (n : V T I R → ℕ) :
    Result (Detail T I R K m) :=
  let a := Bound.given (m+m+1)
  let a0 := fillRows a s.read (Print.grade D h p)
  let a1 := fillRows a s.read (Print.key x)
  let a2 := fillRows a s.read Print.origin
  let a3 := fillRows a s.read Print.record
  let a4 := fillRows a s.read Print.items
  let a5 := fillRows a s.read (Print.word e s)
  let a6 := fillRows a s.read Dir.lastTag
  let a7 := tabulate a (Dir.send e s C n)
  let pass := @List.length Port
  ⟨⟨s.mate,a0.value,a1.value,a2.value,a3.value,a4.value,a5.value,a6.value,a7.value⟩,
    1+1+1+pass [.length,.image,.grade,.bias,.price]+a0.cost+
    pass [.length,.image,.tip]+a1.cost+pass [.length,.image]+a2.cost+
    pass [.length,.image]+a3.cost+pass [.length,.image]+a4.cost+
    pass [.length,.image,.code,.table]+a5.cost+pass [.length,.image]+a6.cost+
    pass [.length,.code,.image,.active,.heights]+a7.cost+1+resultSlots.length⟩

private theorem accounting (m a b c d e f g h : ℕ) :
    let n := m+m+1
    1+1+1+5+(a+n*3)+3+(b+n*3)+2+(c+n*3)+2+(d+n*3)+2+(e+n*3)+
      4+(f+n*3)+2+(g+n*3)+5+h+1+9 =
    1+1+1+5+a+3+b+2+c+2+d+2+e+4+f+2+g+5+h+1+9+n*(7*(1+1+1)) := by
  omega

theorem typeset_ok (e : V T I R ≃ Fin w) (s : RackImage T I R K m) (D h : ℤ)
    (p : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R)) (n : V T I R → ℕ) :
    typeset e s D h p x C n = Print.typeset e s D h p x C n := by
  simp only [typeset,Print.typeset,fillRows_exact,resultSlots,List.length_cons,List.length_nil]
  exact congrArg (Result.mk _) (accounting m _ _ _ _ _ _ _ _)

end Rows

/-- Replace the metadata subcall at all typed call sites. -/
def replay {A : Type} {r : Result A} : Leaf T I R K r → Result A
  | .details e s D h p x C n => Rows.typeset e s D h p x C n
  | _ => r

theorem replay_ok {A : Type} {r : Result A} (l : Leaf T I R K r) : replay l = r := by
  cases l <;> first | rfl | exact Rows.typeset_ok ..


end
end FastLDMI.FixedFrames.ShellCode
