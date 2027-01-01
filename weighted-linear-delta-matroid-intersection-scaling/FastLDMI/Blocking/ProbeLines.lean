import FastLDMI.Blocking.Touches
import FastLDMI.Blocking.SeqPack

/-! Probe positions by a scalar filter on the packed visible half.
One pair of filters is performed per block, using the counting bound
on the product of the block count and the size of the current cut. -/
namespace FastLDMI.Blocking.Emit
open LDMI Forest MM
variable {V E U K : Type} [Field K] [DecidableEq K] {n : ℕ}

namespace Lines

variable [DecidableEq V]

inductive Mode (V : Type)
  | src
  | same (c : V)
  | different (c : V)

def Mode.keep : Mode V → Bool
  | .src => true
  | _ => false

def Mode.mode : Mode V → V → Bool
  | .src => fun _ => false
  | .same c => Deck.only c
  | .different c => Deck.except c

def classify (b : Mode V) (p : Slot V E) : Result Bool :=
  match p.2 with
  | .source => match b with
    | .src => ⟨true,1+2+2+1⟩
    | _ => ⟨false,1+2+2+1⟩
  | _ => match b with
    | .src => ⟨false,1+2+2+1⟩
    | .same c => ⟨decide (p.1=c),1+2+2+2+1⟩
    | .different c => ⟨decide (p.1≠c),1+2+2+2+1+1⟩

theorem classify_spec (b : Mode V) (p : Slot V E) :
    (classify b p).value = Deck.classOf b.keep b.mode p ∧
    (classify b p).cost ≤ 9 := by
  rcases p with ⟨c,w⟩
  cases w <;> cases b <;> exact ⟨rfl,of_decide_eq_true rfl⟩

def choose (Z : Array (Slot V E)) (b : Mode V) (i : Fin n) : Result Bool :=
  match Z[i.val]? with
  | none => ⟨false,1+1+1+2+1⟩
  | some p =>
    let t := classify b p
    ⟨t.value,1+1+1+2+1+2+t.cost⟩

def line (Z : Array (Slot V E)) (b : Mode V) (n : ℕ) :=
  let f := Seq.all n
  let a := Seq.select (choose Z b) f.value
  let r := Seq.maps (fun i => ⟨Deck.addr n i.val false,1+1+1+1+1⟩) a.value
  (⟨r.value,1+f.cost+2+a.cost+1+r.cost⟩ : Result (List (Deck.Addr n)))

theorem choose_spec (Z : List (Slot V E)) (b : Mode V) (i : Fin Z.length) :
    let v := choose (Seq.pack Z).value b i
    v.value = Deck.classOf b.keep b.mode (Z.get i) ∧ v.cost ≤ 17 := by
  obtain ⟨e,h⟩ := classify_spec b (Z.get i)
  simp only [choose,Seq.pack_get,e]
  exact ⟨trivial,by omega⟩

theorem line_spec (Z : List (Slot V E)) (b : Mode V) :
    let v := line (Seq.pack Z).value b Z.length
    v.value = Deck.line Z b.keep b.mode ∧ v.cost ≤ 15+47*Z.length := by
  let f := fun i : Fin Z.length => Deck.classOf b.keep b.mode (Z.get i)
  obtain ⟨e,h⟩ := Seq.select_le (choose (Seq.pack Z).value b) (List.finRange Z.length)
    f (fun i => (choose_spec Z b i).1) (fun i => (choose_spec Z b i).2)
  let L := (List.finRange Z.length).filter f
  obtain ⟨r,k⟩ := Seq.maps_le (T:=5)
    (fun i => ⟨Deck.addr Z.length i.val false,1+1+1+1+1⟩) L _
    (fun _ => rfl) (fun _ => le_rfl)
  have u : L.length ≤ Z.length :=
    (List.length_filter_le ..).trans_eq List.length_finRange
  rw [List.length_finRange] at h
  simp only [line,Seq.all_eq,e]
  refine ⟨r,?_⟩
  unfold L at k u
  omega

def group (Z : Array (Slot V E)) (n : ℕ) (c : V) :=
  let p := line Z (.same c) n
  let q := line Z (.different c) n
  let r := Seq.product p.value q.value
  (⟨r.value,2+3+p.cost+2+3+q.cost+2+r.cost⟩ : Result (List (Deck.Addr n × Deck.Addr n)))

theorem group_spec (Z : List (Slot V E)) (c : V) :
    let p := group (Seq.pack Z).value Z.length c
    p.value = Deck.pairs Z c ∧ p.cost ≤ 45+108*Z.length+19*(Deck.pairs Z c).length := by
  obtain ⟨e,b⟩ := line_spec Z (.same c)
  obtain ⟨f,h⟩ := line_spec Z (.different c)
  obtain ⟨r,k⟩ := Seq.product_spec (Deck.line Z false (Deck.only c)) (Deck.line Z false (Deck.except c))
  have z := Deck.line_le Z false (Deck.only c)
  simp only [group,e,f,Mode.keep,Mode.mode,Deck.pairs]
  exact ⟨r,by omega⟩

end Lines
end FastLDMI.Blocking.Emit
