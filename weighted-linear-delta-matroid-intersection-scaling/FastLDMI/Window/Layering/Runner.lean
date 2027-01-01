import FastLDMI.Window.Layering.Level

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
/-- We keep the downward action only. The upward action is available
through the second tape once rebuilding ends. -/
structure Out (V K : Type) where
  board : Board V K
  order : List V
  act : Session.Capsule V K

abbrev Runner (V K : Type) := Board V K → List V → MM.Result (Out V K)

variable [DecidableEq K] {β : MM.Bank} {hb : 0 < b} {next : Runner V K}

def bottom (v : Axis V) (β : MM.Bank) (hb : 0 < b) : Runner V K :=
  fun t _ =>
  let y := Twin.stop v β hb t.stream
  let j := Twin.start v y.value.main y.value.forms
  ⟨⟨⟨t.info,j.value⟩,v.indices,y.value.act⟩,y.cost+j.cost+steps [
    .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write,
    .write,.write,.write,.write]⟩

def shift (v : Axis V) (β : MM.Bank) (hb : 0 < b) (t : Board V K) :=
  let x := Twin.step v β hb t.stream
  (⟨⟨t.info,x.value⟩,x.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.write,.write,.write]⟩ : Result (Board V K))

def switch (v : Axis V) (β : MM.Bank) (hb : 0 < b) (next : Runner V K) : Runner V K :=
  fun t refs =>
  let y := shift v β hb t
  let z := next y.value refs
  ⟨z.value,y.cost+z.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write]⟩

def cross (v : Axis V) (next : Runner V K) (t : Board V K)
    (h r : V) (l : ℤ) (f : V → K) (o : Store V K) (refs : List V) :=
  let y := fall v t h r l f o
  let z := next y.value.1 refs
  let a := rejoin v z.value.board z.value.order y.value.2
  (⟨⟨a.value.1,a.value.2,z.value.act⟩,y.cost+z.cost+a.cost+steps [
    .read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .write,.write,.write,.write,.write,.write,.write,.write,.write,.write]⟩ :
      Result (Out V K))

def walk (v : Axis V) (β : MM.Bank) (hb : 0 < b) (next : Runner V K) :
    List V → Runner V K
  | [] => switch v β hb next
  | h::tail => fun t refs =>
    match refs,t.info.nodes h with
    | r::rs,.fork l f a c => cross v (walk v β hb next tail) t h r l f ⟨a,c⟩ rs
    | _,_ => ⟨⟨t,v.indices,Pulse.ref⟩,steps [
        .read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,
        .read,.read,.read,.write,.write,.write,.write]⟩

def layer (v : Axis V) (β : MM.Bank) (hb : 0 < b) (owner : V → Option V)
    (E : Finset V) (next : Runner V K) : Runner V K :=
  fun t refs =>
  let o := schedule v owner t.info E
  let w := walk v β hb next o.value t refs
  let s := shift v β hb w.value.board
  ⟨⟨s.value,w.value.order,w.value.act⟩,o.cost+w.cost+s.cost+steps [
    .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.write,.write,.write,.write]⟩

def run (v : Axis V) (β : MM.Bank) (hb : 0 < b) (owner : V → Option V)
    (E : Finset V) : ℕ → Runner V K
  | 0 => bottom v β hb
  | d+1 => layer v β hb owner E (run v β hb owner E d)

end Layering

end
end FastLDMI.Gliding
