import FastLDMI.HI.Code.Run

/-!
Expansion of the two loops of the stable distribution pass in HI.
The caller has already built the histogram. At step n, the table
entries 0 through n are assigned. The cursor writes in the second pass
stay inside this interval by the key bound in HI.Code.Run.bins.
-/
open LDMI
namespace FastLDMI.Audit.Stable
open HI HI.Code

structure Record (A : Type) where
  val : A
  time : ℕ

def pref (c : ℕ → ℕ) : ℕ → Record (ℕ → ℕ)
  | 0 => ⟨fun _ => 0,4⟩
  | n+1 =>
    let y := pref c n
    let v := y.val n + c n
    ⟨Function.update y.val (n+1) v,y.time + (1+1+1+1+1+1)⟩

theorem pref_exact (c : ℕ → ℕ) (n : ℕ) :
    pref c n = ⟨Bins.offsets c n,offsetsTime n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref,ih,Bins.offsets]
    simp [offsetsTime,Nat.add_mul,Nat.add_assoc]

variable {U : Type} [DecidableEq U]

def reset : List U → Record (U → ℕ)
  | [] => ⟨fun _ => 0,4⟩
  | i::l =>
    let y := reset l
    ⟨Function.update y.val i 0,y.time+(1+4)⟩

theorem reset_exact (l : List U) :
    reset l = ⟨fun _ => 0,visit (List.range l.length) (fun _ => 1)⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [reset,ih,visit,List.map_const',List.length_range,List.sum_replicate,
      smul_eq_mul,List.length_cons]
    congr 1
    · funext j; by_cases e : j = i <;> simp [e]
    omega

/-- One key read, a cursor read and a write, one increment and
cursor store, and the output address, in addition to loop control. -/
def place (k : U → ℕ) :
    List U → (ℕ → ℕ) → (U → ℕ) → Record (U → ℕ)
  | [],_,out => ⟨out,4⟩
  | i::l,c,out =>
    let j := k i
    let x := c j
    let y := place k l (Function.update c j (x+1)) (Function.update out i x)
    ⟨y.val,y.time + (1+1+1+1+1+1) + 4⟩

theorem place_exact (k : U → ℕ) (l : List U) (c : ℕ → ℕ) (out : U → ℕ) :
    place k l c out = ⟨Bins.scatter k l c out,visit l (fun _ => 6)⟩ := by
  induction l generalizing c out with
  | nil => rfl
  | cons i l ih =>
    rw [place,Bins.scatter]
    simp only [ih,Bins.bump,visit,List.map_cons,List.sum_cons]
    congr 1
    omega

def distribute (d : Axis U) (k : U → ℕ) (l : List U) (c : ℕ → ℕ) (n : ℕ) :=
  let a := pref c n
  let z := reset d.indices
  let y := place k l a.val z.val
  (⟨y.val,a.time + (z.time+y.time)⟩ : Record (U → ℕ))

theorem distribute_exact (d : Axis U) (k : U → ℕ) (l : List U) (c : ℕ → ℕ) (n : ℕ) :
    distribute d k l c n =
      ⟨Bins.scatter k l (Bins.offsets c n) (fun _ => 0),
        offsetsTime n + distributeTime d.len l⟩ := by
  simp only [distribute,place_exact,pref_exact,reset_exact]
  rfl

end FastLDMI.Audit.Stable
