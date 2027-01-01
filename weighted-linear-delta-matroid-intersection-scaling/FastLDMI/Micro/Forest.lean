import FastLDMI.Micro.Scalar

/-!
# Accessing a persistent record and scanning a finite domain
-/
open LDMI Matrix
open scoped Classical
namespace FastLDMI.Micro.Code
open Arbor
noncomputable section
variable {V A B K : Type} [Field K] [DecidableEq K]
  {n m r l : ℕ} {f : A → Store V K}
  {i : A → V}

def bed (p : Code K n f) := p.use .bed
def nodes (p : Code K n f) := p.use .forest
def roots (p : Code K n f) := p.bed.use .roots
def prices (p : Code K n f) := p.bed.use .prices
def contacts (p : Code K n f) := p.bed.use .contacts
def root (p : Code K n f) (d : Axis V) (q : Code K m i) := p.roots.atIdx d q
def node (p : Code K n f) (d : Axis V) (q : Code K m i) := p.nodes.atIdx d q
def twig (p : Code K n f) (d : Axis V) (q : Code K m i) := p.node d (p.root d q)

abbrev Leaves (V K : Type) := Matrix V V K × Matrix V V K
abbrev More (V K : Type) := Leaves V K ⊕ Payload V K

def inspect {g : A → Twig V K} {a : A → B}
    {b : A × Leaves V K → B} {c : A × Payload V K → B}
    (p : Code K n g) (x : Code K m a) (y : Code K r b) (z : Code K l c) :
    Code K (n+m+r+l+64) (fun v => match g v with
        | .point => a v
        | .pair R J => b (v,(R,J))
        | .fork k u w t => c (v,(k,u,w,t))) := by
  let q := right K A (More V K)
  let u := input K ((A × More V K) × Leaves V K)
  let v := input K ((A × More V K) × Payload V K)
  let h := q.cases ((u.first.first.pair u.last).seq y) ((v.first.first.pair v.last).seq z)
  let k := (p.use .unpack).cases (x.fst Unit) h
  refine (k.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro t
  change Sum.elim _ _ (Arbor.unpack (g t)) = _
  cases g t <;> rfl

theorem exists_scan {W : Type} (s : List W) (r : W → Bool) (b : Bool) :
    s.foldl (fun t i => t || r i) b = true ↔ b = true ∨ ∃ i ∈ s, r i = true := by
  induction s generalizing b with
  | nil => simp
  | cons i s ih =>
    rw [List.foldl_cons,ih]
    simp [or_assoc]

def existsAt {b : A × V → Bool} (d : Axis V) (p : Code K n b) :
    Code K (32+d.len*(n+16)) (fun x => decide (∃ i, b (x,i) = true)) := by
  let s := right K (A × V) Bool
  let y := fold d (.atom (.flag false)) (s.disj (p.fst Bool))
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro x
  apply Bool.eq_iff_iff.mpr
  change d.indices.foldl (fun t i => t || b (x,i)) false = true ↔ _
  rw [exists_scan,decide_eq_true_iff]
  simp [d.contains]

def has {r : A → V → Prop} {b : A × V → Bool} (d : Axis V) (p : Code K n b)
    (w : ∀ x i, b (x,i) = true ↔ r x i) :
    Code K (32+d.len*(n+16)) (fun x => decide (∃ i, r x i)) := by
  refine (existsAt d p).asFunction ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff,w]

end
end FastLDMI.Micro.Code
