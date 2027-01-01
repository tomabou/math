import FastLDMI.Blocking.ProbeLines

/-! Full cost of generating probe positions. All list products and
joins are charged for each emitted pair including duplicates. -/
namespace FastLDMI.Blocking.Emit
open LDMI Forest MM
variable {V E U K : Type} [Field K] [DecidableEq K] {n : ℕ}

namespace Lines
variable [DecidableEq V]

def pins (f : U → Option U) (i : U) : Result (List (U × U)) :=
  match f i with
  | none => ⟨[],1+2+1⟩
  | some j => ⟨[(i,j),(j,i)],1+2+1+2+2+1+3+3⟩

theorem pin_spec (f : U → Option U) (i : U) :
    (pins f i).value = Deck.both f i ∧ (pins f i).cost ≤ 15 := by
  unfold pins Deck.both
  cases f i <;> exact ⟨rfl,of_decide_eq_true rfl⟩

theorem chain (Z : List (Slot V E)) (bb : List V) :
    let p := Seq.stitch (group (Seq.pack Z).value Z.length) bb
    p.value = bb.flatMap (Deck.pairs Z) ∧
    p.cost ≤ 3+(56+108*Z.length)*bb.length+27*(bb.flatMap (Deck.pairs Z)).length := by
  obtain ⟨r,k⟩ := Seq.stitch_spec (group (Seq.pack Z).value Z.length) bb (Deck.pairs Z)
    (fun c => 45+108*Z.length+19*(Deck.pairs Z c).length)
    (fun c => (group_spec Z c).1) (fun c _ => (group_spec Z c).2)
  refine ⟨r,?_⟩
  rw [tally_add,tally_const,tally_mul] at k
  rw [List.length_flatMap] at k ⊢
  unfold tally at k
  nlinarith

def sample (Z : List (Slot V E)) (bb : List V)
    (f : Deck.Addr Z.length → Option (Deck.Addr Z.length)) :=
  let z := Seq.pack Z
  let n := Z.length + Z.length + 1
  let a := Seq.all n
  let s := line z.value .src Z.length
  let u := Seq.stitch (pins f) a.value
  let p := Seq.product s.value a.value
  let q := Seq.product a.value s.value
  let v := Seq.join q.value p.value
  let t := Seq.join v.value u.value
  let b := Seq.stitch (group z.value Z.length) bb
  let r := Seq.join b.value t.value
  (⟨r.value,1+z.cost+1+1+1+1+a.cost+3+s.cost+2+u.cost+2+p.cost+2+q.cost+
    2+v.cost+2+t.cost+3+b.cost+2+r.cost⟩ :
      Result (List (Deck.Addr Z.length × Deck.Addr Z.length)))

theorem sample_spec (Z : List (Slot V E)) (bb : List V)
    (f : Deck.Addr Z.length → Option (Deck.Addr Z.length)) :
    let p := sample Z bb f
    p.value = Deck.touches Z bb f ∧
      p.cost ≤ 300*((1+Z.length)*(1+bb.length)+(Deck.touches Z bb f).length) := by
  let a := List.finRange (Z.length+Z.length+1)
  let s := Deck.line Z true (fun _ => false)
  obtain ⟨u,k⟩ := Seq.stitch_le (pins f) a (Deck.both f)
    (fun i => (pin_spec f i).1) (fun i => (pin_spec f i).2)
  obtain ⟨r,t⟩ := line_spec Z .src
  obtain ⟨p,l⟩ := Seq.product_spec s a
  obtain ⟨q,m⟩ := Seq.product_spec a s
  obtain ⟨w,h⟩ := chain Z bb
  have g : s.length ≤ Z.length := Deck.line_le .. 
  change (line (Seq.pack Z).value .src Z.length).value = s at r
  unfold a at u k l m p q
  rw [List.length_finRange] at k m
  simp only [sample,r,u,p,q,w,Seq.join_eq,Seq.all_eq,(Seq.pack_spec Z).2,List.length_append]
  refine ⟨rfl,?_⟩
  unfold s at g l m ⊢
  simp only [Deck.touches,Deck.forced,List.length_append]
  nlinarith

end Lines
end FastLDMI.Blocking.Emit
