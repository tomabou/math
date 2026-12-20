import LDMI.Machine

/-! Observable finite executions. An event records one elementary action.
The trace is a mathematical observation, not a data structure kept by the
algorithm. Peak counts temporary words, including any retained output.
The allocation conventions of Machine.lean allow storage to be shared
through references. -/
namespace LDMI

inductive Event where
  | fzero | fone | add | sub | mul | isZero | inverse
  | wzero | plus | minus | half | le
  | bit | izero | next | prev | ilt | ieq | imod2 | first | val | eqIdx
  | read | write | alias | tag | project | move | branch
  | scaleIndex | addIndex | start | test | advance
  deriving Repr, DecidableEq

structure Execution (A : Type) where
  value : A
  trace : List Event
  peak : ℕ

variable {K W A B C I : Type} {o : Ops K W}

namespace LoopBound

/-- Read one public dimension, then multiply by a bounded literal. -/
private def term (c : Fin 313) (n : ℕ) : Execution ℕ :=
  ⟨c.val*n,[.read,.scaleIndex],1⟩

private def plus (a b : Execution ℕ) : Execution ℕ :=
  ⟨a.value+b.value,a.trace ++ b.trace ++ [.addIndex],max a.peak (1+b.peak)⟩

/-- This fixed expression is evaluated at every entry to a loop,
including empty loops. No matrix or weight data occur in it. -/
def evaluate {d : Axis I} (k : LoopBound d) : Execution ℕ :=
  let a := k.size.expr
  let s := k.params
  let t := plus (plus (term a.publicSize s.n) (term a.leftSize s.x)) (term a.rightSize s.y)
  ⟨t.value+a.extra.val,t.trace ++ [.addIndex],t.peak⟩

variable {d : Axis I} (k : LoopBound d)

theorem time : k.evaluate.trace.length = 9 := rfl
theorem peak : k.evaluate.peak = 2 := rfl

def indices : List I := d.indices.take k.evaluate.value

theorem full : k.indices = d.indices := by
  change d.indices.take (k.size.expr.eval k.params) = d.indices
  rw [k.size.exactSize, Axis.len, List.take_length]

end LoopBound

namespace Execution

def single (a : A) (e : Event) : Execution A := ⟨a,[e],3⟩

def pair (a : Execution A) (b : Execution B) : Execution (A × B) :=
  ⟨(a.value,b.value), a.trace ++ b.trace ++ [.write,.write], a.peak + b.peak + 2⟩

def seq (a : Execution A) (b : Execution B) : Execution B :=
  ⟨b.value, a.trace ++ .move :: b.trace, a.peak + b.peak + 2⟩

def branch (a : Execution Bool) (b : Execution B) : Execution B :=
  ⟨b.value, a.trace ++ .branch :: b.trace, a.peak + 3 + b.peak⟩

def casesTag (a : Execution A) (b : Execution B) : Execution B :=
  ⟨b.value, a.trace ++ .branch :: .project :: b.trace, a.peak + 3 + b.peak⟩

/-- Even an empty loop performs its exit test. -/
def stop (b : B) : Execution B := ⟨b,[.test],0⟩

/-- The slots of the whole array remain live. A cell is a scalar or a
reference to the value just produced. -/
def write (a : Execution B) (tail : Execution Unit) : Execution Unit :=
  ⟨(), [.test,.move] ++ a.trace ++ [.write,.advance] ++ tail.trace,
    a.peak + 1 + tail.peak⟩

def tab {d : Axis I} (k : LoopBound d) (v : I → B) (r : Execution Unit) : Execution (I → B) :=
  ⟨v,k.evaluate.trace ++ .start :: r.trace, max k.evaluate.peak 3 + r.peak⟩

/-- A scan reuses the storage of the body on successive iterations. -/
def next (a tail : Execution B) : Execution B :=
  ⟨tail.value, .test :: (a.trace ++ [.move,.advance] ++ tail.trace), max a.peak tail.peak⟩

/-- Keep both the old and new accumulator during a transition. -/
def scan {d : Axis I} (k : LoopBound d) (s : Layout K W B) (a body : Execution B) : Execution B :=
  ⟨body.value, a.trace ++ k.evaluate.trace ++ .start :: body.trace,
    a.peak + max k.evaluate.peak 5 + 2 * s.words + body.peak⟩

end Execution

/-- Closed instruction set. No evaluation of a supplied denotation is used.
An array is represented extensionally by its slots. A set uses the same slots
as its Boolean array by Axis.encode_bits and Axis.bits_encode. -/
def Atom.fire {f : A → B} (a : Atom o f) : A → Execution B :=
  match a with
  | .fzero => fun _ => .single o.zero .fzero
  | .fone => fun _ => .single o.one .fone
  | .add => fun x => .single (o.add x.1 x.2) .add
  | .sub => fun x => .single (o.sub x.1 x.2) .sub
  | .mul => fun x => .single (o.mul x.1 x.2) .mul
  | .isZero => fun x => .single (o.isZero x) .isZero
  | .wzero => fun _ => .single o.nil .wzero
  | .plus => fun x => .single (o.plus x.1 x.2) .plus
  | .minus => fun x => .single (o.minus x.1 x.2) .minus
  | .half => fun x => .single (o.half x) .half
  | .le => fun x => .single (o.le x.1 x.2) .le
  | .lit b => fun _ => .single b .bit
  | .izero => fun _ => .single 0 .izero
  | .next => fun x => .single x.succ .next
  | .prev => fun x => .single x.pred .prev
  | .ilt => fun x => .single (decide (x.1 < x.2)) .ilt
  | .ieq => fun x => .single (decide (x.1 = x.2)) .ieq
  | .imod2 => fun x => .single (x % 2) .imod2
  | .first _ => fun _ => .single 0 .first
  | .val => fun x => .single x.val .val
  | @Atom.eqIdx _ _ _ _ _ _ => fun x => .single (decide (x.1 = x.2)) .eqIdx
  | @Atom.member _ _ _ _ _ d => fun x => .single (d.encode x.1 x.2) .read
  | @Atom.view _ _ _ _ _ d => fun x => .single (d.bits x) .alias
  | .pack t => fun x => .single (t.pack x) .alias
  | .unpack t => fun x => .single (t.unpack x) .alias
  | .pairL => fun x => .single x.1 .project
  | .pairR => fun x => .single x.2 .project
  | .left => fun x => .single (.inl x) .tag
  | .right => fun x => .single (.inr x) .tag
  | .no => fun _ => .single none .tag
  | .yes => fun x => .single (some x) .tag
  | .skip => fun x => .single x .move
  | .read _ => fun x => .single (x.1 x.2) .read

theorem Atom.fire_spec {f : A → B} (a : Atom o f) (x : A) :
    (a.fire x).value = f x ∧ (a.fire x).trace.length = 1 ∧ (a.fire x).peak = 3 := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

/-- Aliasing changes the type of a reference without touching its stored
fields. In particular, the rule for a mask demands the exact input bits.
The inverse map only occurs in the witness for existence. -/
def Execution.aliases (r : Execution B) (decode : B → A) (x : A) : Prop :=
  decode r.value = x ∧ r.trace = [.alias] ∧ r.peak = 3

private theorem alias_iff (f : A → B) (g : B → A) (l : ∀ x, g (f x) = x)
    (h : ∀ y, f (g y) = y) (x : A) (r : Execution B) :
    r.aliases g x ↔ r = .single (f x) .alias := by
  constructor
  · rcases r with ⟨b,t,n⟩
    rintro ⟨e,rfl,rfl⟩
    exact congrArg (fun y => Execution.single y .alias) ((h b).symm.trans (congrArg f e))
  · rintro rfl
    exact ⟨l x,rfl,rfl⟩

def Atom.Fires {f : A → B} (a : Atom o f) (x : A) (r : Execution B) : Prop :=
  match a with
  | @Atom.view _ _ _ _ _ d => r.aliases d.encode x
  | .pack t => r.aliases t.unpack x
  | .unpack t => r.aliases t.pack x
  | b => r = b.fire x

theorem Atom.fires_iff {f : A → B} (a : Atom o f) (x : A) (r : Execution B) :
    a.Fires x r ↔ r = a.fire x := by
  cases a <;> try exact Iff.rfl
  · exact alias_iff _ _ (Axis.encode_bits _) (Axis.bits_encode _) _ _
  · exact alias_iff _ _ (Tag.unpack_pack _) (Tag.pack_unpack _) _ _
  · exact alias_iff _ _ (Tag.pack_unpack _) (Tag.unpack_pack _) _ _

def guarded (o : Ops K W) (x : K) : Execution K :=
  if o.isZero x then ⟨o.zero,[.isZero,.branch,.fzero],3⟩
  else ⟨o.inv x,[.isZero,.branch,.inverse],3⟩

end LDMI
