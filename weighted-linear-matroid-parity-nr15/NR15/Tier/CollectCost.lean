import NR15.Tier.Collect

/-! Sparse scans cost the number of word entries including padding of
the given lists. No charge depends on the size of their universe. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Sparse
open NR53 NR15.Tier.Stream
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T U : I → ℝ}

theorem fixed_nil {X : Type} : Fixed F (fun _ : X => nil) :=
  ((Fixed.num 0).pair ((Fixed.num 0).empty.pair (Fixed.num 0).empty)).pair
    (Fixed.bit false).empty

theorem paid_add (N : I → ℕ) (c : I → Bag) (L : I → Ids)
    (h : Budget T) (le : ∀ i, ((L i).1:ℝ) ≤ T i) :
    Paid F (fun i => (N i,c i,L i)) (fun i => add (N i) (c i) (L i)) T :=
  paid_scan Fixed.right.snd.fst Fixed.right.fst
    (show Fixed F (fun z : ((ℕ × Bag × Ids) × ℕ) × Bag =>
      put z.1.1.1 z.2 (z.1.1.2.2.2 z.1.2)) by circuit)
    _ h le

theorem paid_extend (N : I → ℕ) (all : Bool) (c : I → Bag) (L : I → Ids)
    (h : Budget T) (le : ∀ i, ((L i).1:ℝ) ≤ T i) :
    Paid F (fun i => (N i,c i,L i)) (fun i => extend (N i) all (c i) (L i)) T := by
  have v := paid_add (F := F) N c L h le
  exact (Paid.input.snd.fst.pair v).thenFixed
    (show Fixed F (fun z : Bag × Bag =>
      if all then z.2 else if z.2.1.1 ≤ z.1.1.1+1 then z.1 else z.2) by circuit) h

variable (N n : I → ℕ) (L : I → Mem Ids) (h : Budget T) (g : Budget U)
  (count : ∀ i, (n i:ℝ)*U i ≤ T i)
  (length : ∀ i j, j < n i → ((L i j).1:ℝ) ≤ U i)

include h g count length in
theorem paid_collect (all : Bool) :
    Paid F (fun i => (N i,n i,L i)) (fun i => collect (N i) all (L i) (n i)) T := by
  let x := fun i => (N i,n i,L i)
  let s := fun i => collect (N i) all (L i)
  apply Paid.loop (n := n) (s := s) h g 1 (by simpa using count)
    Paid.input.snd.fst (fixed_nil.paid _ h)
  let y := fun j : Tick n => ((x j.1,j.2.val),s j.1 j.2.val)
  have k : Budget (fun j : Tick n => U j.1) := fun j => g j.1
  have f : Fixed F (fun z : ((ℕ × ℕ × Mem Ids) × ℕ) × Bag =>
      (z.1.1.1,z.2,z.1.1.2.2 z.1.2)) := by circuit
  exact (f.paid y k).seq (paid_extend _ all _ _ k (fun j => length _ _ j.2.isLt))

def flags (N n : ℕ) (L : Mem Ids) := tab (fun _ => false) n (fun j => tabulate N (L j))

include h g count length in
theorem paid_flags :
    Paid F (fun i => (N i,n i,L i)) (fun i => flags (N i) (n i) (L i)) T := by
  let x := fun i => (N i,n i,L i)
  apply Paid.tabulate (n := n) (f := fun i j => tabulate (N i) (L i j)) h g 1
    (by simpa using count) Paid.input.snd.fst ((Fixed.bit false).empty.paid _ h)
  let y := fun j : Tick n => (x j.1,j.2.val)
  have k : Budget (fun j : Tick n => U j.1) := fun j => g j.1
  let p := Paid.input (F := F) (a := y) (T := fun j => U j.1)
  have b := p.thenFixed
    (show Fixed F (fun z : (ℕ × ℕ × Mem Ids) × ℕ => z.1.2.2 z.2) by circuit) k
  exact ((p.fst.fst.pair ((fixed_nil.paid _ k).pair b)).seq
    (paid_add _ _ _ k (fun j => length _ _ j.2.isLt))).snd

end NR15.Tier.Sparse
