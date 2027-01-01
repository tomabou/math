import FastLDMI.Platter.Search

/-! # Root-search implementation after erasing the rate parameters -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter.Concrete
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 2300
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {b n : ℕ} {ε : ℝ}
open MM.Schur

/-- All numeric control values and the two finite banks used at this call. -/
structure Settings (V K : Type) where
  axis : Axis V
  N : ℕ
  ties : Bool
  desk : Desk V K
  q : MM.Kernels
  menu : MM.Bank

def erase (d : Plan ε V K) : Settings V K :=
  ⟨d.axis,d.N,d.ties,d.desk,d.q.kernels,d.menu⟩

def matrix (q : MM.Kernels) (p : MM.Bank) (N : ℕ) (A B : Sq K b) := do
  let r ← ref q
  let s ← ref r.wide
  let G ← invoke (generalized s A)
  Grid.run p N B G

def repair (v : Axis V) (r : V ≃ Fin n) (q : MM.Kernels) (p : MM.Bank) (N : ℕ)
    (e : Fin b → V) (price : V → ℤ) (z : Spoke.Cell V K)
    (A : Matrix V V K) (B : Sq K b) := do
  let a ← original v (slots b) e price z
  let t ← matrix q p N a B
  multiply v r p N e A t

def issue (d : Settings V K) (mate : V → V) (X : Store V K)
    (e : Fin b → V) (idx : V → Fin b) (h : V) := do
  let i ← Pulse.read idx h
  let x ← ref X.nodes
  let v ← Pulse.read x h
  let l ← Pulse.join v e
  let j ← Pulse.join i l
  let l' ← Pulse.join h j
  let j' ← Pulse.join mate l'
  call (d.desk.process b) (d.desk.det b) j' ⟨∅,fun _ => 0,0,fun _ => ∅⟩

def service (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (e : Fin b → V) (idx : V → Fin b) (y : State V K) := do
  let u ← issue d mate X e idx h
  let z₀ ← Pulse.read z h
  let q ← ref X.q
  let A ← ref y.table
  let B ← ref u.vector
  let C ← repair d.axis π d.q d.menu d.N e q z₀ A B
  commit y e idx h u C

def start (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V)
    (l : List V) (b : Fin l.length) (y : State V K) := do
  let e ← vector l
  let idx ← Slate.index d.axis (slots l.length) e b
  service d π mate X z h e idx y

def attempt (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (h : V) (l : List V) (y : State V K) :=
  inspect l (fun _ => ref y)
    (fun i t => start d π mate X z h (i::t) ⟨0,Nat.succ_pos _⟩ y)

def step (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (h : V) (y : State V K) := do
  let b ← bit H h
  let i ← Pulse.read mate h
  let u ← equal d.axis i h
  let skip ← either b u
  test skip (fun _ => ref y) fun _ => do
    let m ← ref X.m
    let l ← collect d.axis m h
    attempt d π mate X z h l y

def cycle (d : Settings V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (l : List V) (y : State V K) :=
  roll l ref y (step d π mate X z H)

def highTest (d : Settings V K) (g : ℕ) (m : V → V) (b : V → ℕ) (i : V) := do
  let j ← Pulse.read m i
  let q ← equal d.axis j i
  let t ← Pulse.read b i
  let p ← qualify d.ties d.N g t
  let r ← Pulse.neg p
  Pulse.both q r

def labels (d : Settings V K) (g : ℕ) (m : V → V) := do
  let l ← ref d.axis.indices
  let b ← Slate.number d.axis l m
  Pulse.mask d.axis (highTest d g m b)

def form (d : Settings V K) (mate : V → V) (X : Store V K)
    (A : Matrix V V K) (z : V → Spoke.Cell V K) (g : ℕ) := do
  let m ← ref X.m
  let C ← Pulse.mask d.axis fun _ => ref true
  let l ← Slate.children d.axis C m
  let H ← labels d g m
  let i ← OrderTape.arrays d.axis d.axis.indices (.refl _)
  let y ← seed d.axis m A z
  let u ← cycle d i mate X z H l y
  showView m C H u

omit [Fintype V] in
/-- The scalar instructions and the returned view are unchanged. -/
theorem form_eq (d : Plan ε V K) : form (erase d) = Platter.form d := rfl

end
end FastLDMI.Platter.Concrete
