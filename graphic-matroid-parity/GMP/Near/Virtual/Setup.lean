import GMP.Near.Virtual.Regions

/-!
# Constructing the static forest for arbitrary unsorted occurrences

Both passes use exactly the same construction. The query tape can
contain arbitrary inorder positions, including a fork or a repeated
leaf. Slot count includes all inactive holes and the zero sentinel.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample

abbrev Plan := ℕ × Source

def prepare (p : Sample.Job → Run Tape) (f : Source → Run Data) (x : Plan) :=
  Cost.bind (p ((x.2.1.1,x.1),x.2.2.2.1)) fun t =>
  f (x.2.1,x.2.2.1,t,x.2.2.2.2)

def setup := prepare Sample.reorder build

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedPrepare {p : Sample.Job → Run Tape} {f : Source → Run Data}
    (hp : Checked F (fun x => keep x (p x))) (hf : Checked F (fun x => keep x (f x))) :
    Checked F (fun x => keep x (prepare p f x)) := by
  have first : Move F (fun x : Plan =>
      ((x.2.1,x.2.2.1,x.2.2.2.2),(x.2.1.1,x.1),x.2.2.2.1)) := by certify_cost
  have second : Move F (fun z : (Config × Store × Tape) × Sample.Job × Tape =>
      ((z.2.1.1.2,z.2.1.2),z.1.1,z.1.2.1,z.2.2,z.1.2.2)) := by certify_cost
  have out : Move F (fun z : (ℕ × Tape) × Source × Data =>
      ((z.1.1,z.2.1.1,z.2.1.2.1,z.1.2,z.2.1.2.2.2),z.2.2)) := by certify_cost
  have done := Checked.output (.input second (.frame hf)) out
  exact .pipe (.input first (.frame hp)) done

theorem checkedSetup : Checked F (fun x => keep x (setup x)) :=
  checkedPrepare checkedReorder checkedBuild

end Syntax

structure Partition (s : Store) (l q : Tape) (R N K H G : ℕ) (y : Data) : Prop where
  trace : Transcript s y.1 q R N K H y.2.1 y.2.2.1
  binary : Binary s y.1 R N K H y.2.2.1 y.2.2.2
  size : y.1.size = slots R l.size G+1
  few : ∀ {u}, Live y.1 u → N < idAt y.1 u → ∀ d,
    Few l (owner y.1 u) (Search.Geometry.region s (terminal s y.1 y.2.2.2 u d)) (G+G)

variable {s : Store} {l t q : Tape} {R N K H G : ℕ} {y : Data}

theorem Built.partition (h : Built s t q R N K H G y) (o : Reordered l t) :
    Partition s l q R N K H G y := by
  refine ⟨h.trace,h.binary,?_,fun hu big d => h.few o hu big d⟩
  rw [o.1,h.book.slots.size]

theorem prepare_spec {p : Sample.Job → Run Tape} {f : Source → Run Data}
    (hp : let v := p ((R,N),l)
      Reordered l v.1 ∧ Ordered R N v.1 ∧ v.2 ≤ 122+44*(R+N)+145*l.size)
    (hf : ∀ t, Ordered R N t →
      let y := f ((R,G,K,H),s,t,q)
      Built s t q R N K H G y.1 ∧ y.2 ≤ 2700*(R+K+H+t.size/G+q.size+1)) :
    let v := prepare p f (N,(R,G,K,H),s,l,q)
    Partition s l q R N K H G v.1 ∧ v.2 ≤ 3000*(R+N+K+H+l.size+q.size+1) := by
  obtain ⟨o,order,c⟩ := hp
  obtain ⟨b,cost⟩ := hf _ order
  have div := Nat.div_le_self l.size G
  rw [← o.1] at cost
  exact ⟨b.partition o,by simp only [prepare,Cost.bind]; omega⟩

theorem setup_spec (tree : Physical s N K H) (tok : Sample.Fits R N l)
    (fit : Sample.Fits R K q) (pos : 0 < G) :
    let v := setup (N,(R,G,K,H),s,l,q)
    Partition s l q R N K H G v.1 ∧ v.2 ≤ 3000*(R+N+K+H+l.size+q.size+1) :=
  prepare_spec (p := reorder) (f := build) (reorder_spec tok)
    (fun _ h => build_spec tree h fit pos)

end GMP.Near.Virtual
