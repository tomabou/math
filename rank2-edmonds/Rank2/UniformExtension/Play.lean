import Rank2.UniformExtension.Virtual

/-! Executing the scalar gates. Even if no gate is shared, charging the
generation on every invocation fits the per-operation multiplier. The
factor 64 also allows traversing each emitted syntax node during execution. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM

variable {n : ℕ} {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

def lit (b : Bool) : Act n K (State n K) := fun E =>
  let e := (Panels.numeral n b : Emit (Block n) _)
  let r := e.tape.exec (fun _ => 0) E
  ⟨(E,r.val),64*(e.work+r.work)+32⟩

/-- Select the constructor before asking for any large nested tape.
In particular addition and subtraction build no elimination kernel. -/
def emitArith (n : ℕ) : Arith → Emit (Triple n) (Two n)
  | .add => Panels.plain (Panels.addition n)
  | .sub => Panels.plain UniformElim.diff
  | .mul => Panels.plain (blocks.build n n n n)
  | .div => (panels n).quotient

theorem emitArith_eq (n : ℕ) (o : Arith) : emitArith n o = (panels n).bin o := by
  cases o <;> rfl

def bin (o : Arith) (x y : State n K) : Act n K (State n K) := fun E =>
  let e := emitArith n o
  let r := e.tape.exec (fun _ => 0) (E,x,y)
  ⟨r.val,64*(10000+e.work+r.work)+32⟩

def probe (x : State n K) : Act n K Bool := fun E =>
  let e := (panels n).probe
  let r := e.tape.exec (fun _ => 0) (E,x)
  ⟨r.val,64*(10000+e.work+r.work)+32⟩

def tariff (n w : ℕ) := 64*((panels n).emission+w)

variable {s : Spectrum n K L} {w : ℕ} {E x y : State n K}
  {u v : Fin n → L}

theorem checked_lit (hc : Extension.Correct s w (panels n).gates)
    (he : s.Valid (graph E)) (b : Bool) :
    Check s (tariff n w) (Link s .num) E (lit b)
      (fun _ => Run.step (if b then (1 : L) else 0)) 32 := by
  let e := (Panels.numeral n b : Emit (Block n) _)
  have hh := Tape.agrees (fun _ => 0) e.tape E
  have ht := hc.lit b (graph E)
  let r := e.tape.exec (fun _ => 0) E
  let t := Extension.exec e.code (graph E)
  have hv : graph r.val = t.val := hh.1
  have hw : r.work = t.work := hh.2.1
  have hb : e.work ≤ (panels n).emission := by
    unfold e Panels.emission
    cases b <;> omega
  refine ⟨he,fun i hi => ⟨hi,?_,?_⟩⟩
  · change s.See i (graph r.val) (if b then (1:L) else 0)
    rw [hv]
    exact ht.1 i
  change 64*(e.work+r.work)+32 ≤ 32+tariff n w*1
  have hu : t.work ≤ w := ht.2
  unfold tariff
  omega

theorem checked_probe (hc : Extension.Correct s w (panels n).gates)
    (he : s.Valid (graph E)) (hx : Follows s E .num x u) :
    Check s (tariff n w) (Link s .flag) E (probe x)
      (fun i => Run.step (decide (u i = 0))) 32 := by
  let e := (panels n).probe
  let r := e.tape.exec (fun _ => 0) (E,x)
  let t := Extension.exec e.code (graph E,graph x)
  have hh := Tape.agrees (fun _ => 0) e.tape (E,x)
  have hv : (graph r.val.1,r.val.2) = t.val := hh.1
  have hw : r.work = t.work := hh.2.1
  have ht := hc.zero (graph E) (graph x) u he hx
  change s.Valid t.val.1 ∧ _ at ht
  have hz : graph r.val.1 = t.val.1 := congrArg Prod.fst hv
  have hb : 10000+e.work ≤ (panels n).emission := by
    unfold e Panels.emission
    omega
  refine ⟨hz.symm ▸ ht.1,fun i hi => ?_⟩
  change s.Live (graph r.val.1) i at hi
  rw [hz] at hi
  obtain ⟨hl,hu,h₁⟩ := ht.2 i hi
  have hu' : t.val.2 = decide (u i = 0) := hu
  refine ⟨hl,(congrArg Prod.snd hv).trans hu',?_⟩
  change t.work ≤ w*1 at h₁
  change 64*(10000+e.work+r.work)+32 ≤ 32+tariff n w*1
  unfold tariff
  omega

theorem checked_bin (hc : Extension.Correct s w (panels n).gates)
    (he : s.Valid (graph E)) (hx : Follows s E .num x u) (hy : Follows s E .num y v)
    (o : Arith) :
    Check s (tariff n w) (Link s .num) E (bin o x y)
      (fun i => Run.step (o.eval (u i) (v i)) o.cost) 32 := by
  unfold bin
  simp only [emitArith_eq]
  let e := (panels n).bin o
  let r := e.tape.exec (fun _ => 0) (E,x,y)
  let t := Extension.exec e.code (graph E,graph x,graph y)
  have hh := Tape.agrees (fun _ => 0) e.tape (E,x,y)
  have hv : (graph r.val.1,graph r.val.2) = t.val := hh.1
  have hw : r.work = t.work := hh.2.1
  have ht := hc.bin o (graph E) (graph x,graph y) (fun i => (u i,v i)) he
    (fun i hi => ⟨hx i hi,hy i hi⟩)
  change s.Valid t.val.1 ∧ _ at ht
  have hz : graph r.val.1 = t.val.1 := congrArg Prod.fst hv
  have hb : 10000+e.work ≤ (panels n).emission := by
    unfold e Panels.emission
    cases o <;> omega
  refine ⟨hz.symm ▸ ht.1,fun i hi => ?_⟩
  change s.Live (graph r.val.1) i at hi
  rw [hz] at hi
  obtain ⟨hl,hu,h₁⟩ := ht.2 i hi
  refine ⟨hl,?_,?_⟩
  · change s.See i (graph r.val.2) (o.eval (u i) (v i))
    rw [show graph r.val.2 = t.val.2 from congrArg Prod.snd hv]
    exact hu
  have ho : (Extension.exec (Code.op o .fst .snd :
      Code (Both Scalar Scalar) Scalar) (u i,v i)).work = o.cost := by
    change 0 + (0 + o.cost) = o.cost
    rw [zero_add,zero_add]
  rw [ho] at h₁
  change t.work ≤ w*o.cost at h₁
  change 64*(10000+e.work+r.work)+32 ≤ 32+tariff n w*o.cost
  unfold tariff
  cases o <;> simp only [Arith.cost] at h₁ ⊢ <;> omega

end Rank2.UniformExtension.Virtual
