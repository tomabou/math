import NR53.StrandDisplay

/-! Tally candidates via one find per item. The take predicate can itself be a charged query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

theorem fixed_raise {a : X → Mem ℕ} {k i : X → ℕ} {b : X → Bool}
    (x : Fixed F a) (y : Fixed F k) (p : Fixed F i) (t : Fixed F b) :
    Fixed F (fun j => raiseAt (a j) (k j) (i j) (b j)) :=
  let d := p.inc (.num 1)
  (t.both ((x.get y).lt d)).branch (x.put y d) x

theorem paid_tally {f : I → Mem Bool}
    (k : Paid F r K T) (a : Paid F r L T) (d : Paid F r D T)
    (h : Budget T) (g : Budget U) (v : ∀ i, (K i:ℝ) ≤ U i)
    (l : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (u : Paid F (fun j : I × ℕ => (r j.1,j.2))
      (fun j => f j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => tally (Union.find (L i) (K i)) (f i) (D i)) T := by
  refine (Paid.input.pair (k.pair (a.pair d))).seq ?_
  let y := fun i => (r i,K i,L i,D i)
  apply Tape.paid_fold (f:=fun i b j => raiseAt b (Union.find (L i) (K i) j) j (f i j))
    h g Paid.input.snd.snd.snd ((Fixed.num 0).empty.paid y h) l
  let J := I × Mem ℕ × ℕ
  let t := fun j : J => (y j.1,j.2.1,j.2.2)
  have b : Budget (fun j : J => U j.1) := fun j => g j.1
  have z := Paid.input (a:=t) (F:=F) (T:=fun j => U j.1)
  have e := (z.fst.fst.pair z.snd.snd).seq (u.pull (fun j : J => (j.1,j.2.2)))
  have w := Union.paid_find z.fst.snd.snd.fst z.fst.snd.fst z.snd.snd b (fun j => v j.1)
  exact ((z.snd.fst.pair w).pair (z.snd.snd.pair e)).thenFixed
    (fixed_raise Fixed.left.fst Fixed.left.snd Fixed.right.fst Fixed.right.snd) b

/-! Compute the three maxima and the missing-vertex witness from physical records and order queries. -/
set_option maxHeartbeats 650000 in
theorem paid_view (z : Paid F r A T) (w : Paid F r K T) (d : Paid F r V T)
    (b : Paid F r B T) (c : Paid F r C T)
    (h : Budget T) (g : Budget U) (v : ∀ i, (K i:ℝ) ≤ U i)
    (p : ∀ i, (access (A i).1.1:ℝ) ≤ U i)
    (l : ∀ i, ((V i).2.1:ℝ)*U i ≤ T i) :
    Paid F r (fun i => view (A i) (K i) (V i) (B i) (C i)) T := by
  refine ((z.pair w).pair (d.pair (b.pair c))).seq ?_
  let y := fun i => ((A i,K i),V i,B i,C i)
  have m := Paid.input (F:=F) (a:=y) (T:=T)
  let a := fun j : I × ℕ => (y j.1,j.2)
  have u : Budget (fun j : I × ℕ => U j.1) := fun j => g j.1
  have r := Fixed.var (F:=F) (X:=((Strip F × ℕ) × Links × Mem ℕ × Mem ℕ) × ℕ)
  have k := r.fst.snd.snd
  have k₁ := (k.fst.get r.snd).eq r.snd
  have k₂ := k₁.both ((k.snd.get r.snd).eq (.num 0)).neg
  have e := paid_when (r.fst.fst.fst.paid a u) (r.snd.paid a u) (fun j => p j.1)
  have t := e.thenFixed (Fixed.var.eq (.num 0)) u
  have all (f : I → Mem Bool)
      (e : Paid F a (fun j => f j.1 j.2) (fun j => U j.1)) :=
    paid_tally (f:=f) m.fst.snd m.snd.fst.fst m.snd.fst.snd h g v l e
  exact m.fst.pair (m.snd.fst.fst.pair
    ((all (fun i => rowOK (B i) (C i)) (k₂.paid a u)).pair
    ((all (fun i => hubOK (B i)) (k₁.paid a u)).pair
    ((all (fun _ _ => true) ((Fixed.bit true).paid a u)).pair
    (all (fun i => freeAt (A i)) t)))))

end NR53.Reserve.Strand
