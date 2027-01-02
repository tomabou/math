import NR15.Tier.Palette

/-! Preparing the common-coordinate list and finding all exterior rows
costs a sparse scan and an extra linear pass over the common list. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Sparse Trim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {T U : I → ℝ}

omit [DecidableEq F] in
theorem GreedySet.center_bound {x : Input F} {n : ℕ} {L : Mem Ids} (g : GreedySet x n L)
    (a : Mem ℕ) : (palette x a n L).1.1 ≤ 13*width x := by
  obtain ⟨W,hw,d,K,f,leg,key,v,price,greed⟩ := g
  let := hw
  let := d
  obtain ⟨J,m,e⟩ := family_bound K f leg price
  have r := core_bound (L := L) (n := n) (J := J) (fun j p => e _ (greed ⟨j,p⟩))
  have z : (collect (limit x) false L n).1.1 = (core (even x).pairs L n).card :=
    (collect_valid _ _ _ _).size
  change black x + 2*(collect (limit x) false L n).1.1 ≤ 13*(black x+1)
  omega

theorem paid_center (x : I → Input F) (a : I → Mem ℕ) (w : I → Index)
    (h : Budget T) (bound : ∀ i, ((center (x i) (a i) (w i)).1:ℝ) ≤ T i) :
    Paid F (fun i => (x i,a i,w i)) (fun i => center (x i) (a i) (w i)) T := by
  let X := Input F × Mem ℕ × Index
  have f : Fixed F (fun z : X => black z.1+2*z.2.2.1) := by circuit
  exact (f.paid _ h).pair (Fixed.payTab f (Fixed.num 0)
    (show Fixed F (fun z : X × ℕ => centerAt z.1.1 z.1.2.1 z.1.2.2 z.2) by circuit)
    _ h bound)

theorem paid_marked (c : I → Ids) (h : Budget T) (bound : ∀ i, ((c i).1:ℝ) ≤ T i) :
    Paid F c (fun i => markedAxes (c i)) T :=
  paid_scan Fixed.left (Fixed.bit false).empty
    (show Fixed F (fun z : (Ids × ℕ) × Mem Bool =>
      store z.2 (z.1.1.2 z.1.2) true) by circuit) _ h bound

theorem paid_extra (N : I → ℕ) (u : I → Mem Bool) (L : I → Ids)
    (h : Budget T) (le : ∀ i, ((L i).1:ℝ) ≤ T i) :
    Paid F (fun i => (N i,u i,L i)) (fun i => extra (N i) (u i) (L i)) T :=
  paid_scan Fixed.right.snd.fst Fixed.left
    (show Fixed F (fun z : ((ℕ × Mem Bool × Ids) × ℕ) × ℕ =>
      let j := z.1.1.2.2.2 z.1.2
      if j < z.1.1.1 then if z.1.1.2.1 j then z.2 else j else z.2) by circuit)
    _ h le

abbrev TipArg (F : Type) := (Input F × Mem ℕ) × (Mem Bool × Mem Bool) × ℕ × Mem Ids

variable (x : I → Input F) (a : I → Mem ℕ) (n : I → ℕ) (L : I → Mem Ids)
  (h : Budget T) (g : Budget U) (count : ∀ i, (n i:ℝ)*U i ≤ T i)
  (length : ∀ i j, j < n i → ((L i j).1:ℝ) ≤ U i)

include h g count length in
theorem paid_tips (b : Bool) (u : I → Mem Bool) (c : I → Ids) :
    Paid F (fun i => ((x i,a i),(u i,markedAxes (c i)),n i,L i))
      (fun i => tips (x i) (a i) (u i) (c i) (n i) (L i) b) T := by
  let v := fun i => ((x i,a i),(u i,markedAxes (c i)),n i,L i)
  apply Paid.tabulate (n := n) (f := fun i j => outside (x i) (a i) (markedAxes (c i))
    (extra (limit (x i)) (u i) (L i j)) b)
    h g 1 (by simpa using count) Paid.input.snd.snd.fst ((Fixed.num 0).paid _ h)
  let arg := fun j : Tick n => (v j.1,j.2.val)
  have r : Budget (fun j : Tick n => U j.1) := fun j => g _
  have f : Fixed F (fun z : TipArg F × ℕ =>
      (limit z.1.1.1,z.1.2.1.1,z.1.2.2.2 z.2)) := by circuit
  have e := (f.paid arg r).seq
    (paid_extra _ _ _ r (fun j => length _ _ j.2.isLt))
  exact (Paid.input.fst.pair e).thenFixed
    (show Fixed F (fun z : TipArg F × ℕ =>
      outside z.1.1.1 z.1.1.2 z.1.2.1.2 z.2 b) by cases b <;> circuit) r

include h g count length in
theorem paid_palette (bound : ∀ i, ((palette (x i) (a i) (n i) (L i)).1.1:ℝ) ≤ T i) :
    Paid F (fun i => ((x i,a i),n i,L i))
      (fun i => palette (x i) (a i) (n i) (L i)) T := by
  let p := Paid.input (F := F) (a := fun i => ((x i,a i),n i,L i)) (T := T)
  let q := fun i => collect (limit (x i)) false (L i) (n i)
  let c := fun i => center (x i) (a i) (q i).1
  have e : Paid F (fun i => ((x i,a i),n i,L i)) q T :=
    ((p.fst.fst.thenFixed (show Fixed F (fun z : Input F => limit z) by circuit) h).pair
      p.snd).seq (paid_collect _ _ _ h g count length false)
  have r := (p.fst.fst.pair (p.fst.snd.pair e.fst)).seq (paid_center x a _ h bound)
  have m := r.seq (paid_marked c h bound)
  have v := p.fst.pair ((e.snd.pair m).pair p.snd)
  exact r.pair (v.seq ((paid_tips x a n L h g count length true _ c).pair
    (paid_tips x a n L h g count length false _ c)))

end NR15.Tier.Builder
