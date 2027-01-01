import FastLDMI.Audit.Sites.Local

/-!
# Returning the length together with the compact array

The counter increment in each list step advances the write position.
Starting at zero, the final position is exactly the input length. The two
projections below implement the packed inspection, including the comparison
in the local hub lookup, with no later traversal to extract a size.
-/
namespace FastLDMI.Audit.Closures
open Arms Arms.Dag Arms.Coordinates
variable {A V K : Type} [DecidableEq V] [Field K]

abbrev Block (A : Type) := Σ n : ℕ, Fin n → A

def collect : List A → Measured (Block A)
  | [] => ⟨⟨0,Fin.elim0⟩,steps [.read,.jump,.write]⟩
  | v::l =>
    let t := collect l
    ⟨⟨t.result.1+1,Fin.cons (α := fun _ => A) v t.result.2⟩,
      t.time+steps [.read,.jump,.read,.jump,.read,.write,.add,.write]⟩

theorem collect_exact (l : List A) :
    collect l = ⟨⟨l.length,(compact l).result⟩,(compact l).time⟩ := by
  induction l with
  | nil => rfl
  | cons v l h => rw [collect,h,compact]; rfl

/-- `some` indicates that the destination cell has been written. No
option tag is needed at an actual read, by `write_ok`. -/
def write (old : ℕ → Option A) : List A → ℕ → Measured (ℕ × (ℕ → Option A))
  | [],i => ⟨(i,old),steps [.read,.jump,.write]⟩
  | v::l,i =>
    let t := write old l (i+1)
    ⟨(t.result.1,Function.update t.result.2 i (some v)),
      t.time+steps [.read,.jump,.read,.jump,.read,.write,.add,.write]⟩

theorem write_ok (old : ℕ → Option A) (l : List A) (i : ℕ) :
    let r := write old l i
    let t := collect l
    r.time = t.time ∧ r.result.1 = i+t.result.1 ∧
    ∀ j : Fin t.result.1, r.result.2 (i+j.val) = some (t.result.2 j) := by
  induction l generalizing i with
  | nil => exact ⟨rfl,rfl,fun j => Fin.elim0 j⟩
  | cons v l ih =>
    obtain ⟨a,b,c⟩ := ih (i+1)
    rw [write,collect]
    dsimp only
    refine ⟨by rw [a],by rw [b]; omega,?_⟩
    intro j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.cons_succ,Fin.val_succ]
      rw [Function.update_of_ne (by omega : i+(j.val+1) ≠ i),
        show i+(j.val+1) = i+1+j.val by omega]
      exact c j

def hit (h : V → V) (l : List V) (a : Block V) (i : Fin a.1) : Measured (Fin a.1) :=
  let k := seek (h (a.2 i)) l
  ⟨if m : k.result < a.1 then ⟨k.result,m⟩ else i,
    k.time+steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.write]⟩

def localize (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    Measured (Σ n : ℕ, (Fin n → V) × FastLDMI.Scan.Data (Fin n) K) :=
  let t := collect l
  let n := t.result.1
  let p := t.result.2
  let g := table n (hit h l t.result)
  let r := table n (fun i => Measured.mk (f (p i)) (steps [.read,.read,.read]))
  let w := table n (fun i => table n (fun j =>
    Measured.mk (B (p i) (p j)) (steps [.read,.read,.read,.read,.read])))
  ⟨⟨n,p,⟨g.result,Matrix.of w.result,r.result⟩⟩,t.time+g.time+r.time+w.time+
    steps [.read,.read,.jump,.read,.jump,.read,.jump,.read,.jump,.write,.write,.write]⟩

theorem localize_exact (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    localize h B f l =
      ⟨⟨l.length,(compact l).result,(packed h B f l).result⟩,(packed h B f l).time⟩ := by
  unfold localize
  rw [collect_exact]
  rfl

end FastLDMI.Audit.Closures
