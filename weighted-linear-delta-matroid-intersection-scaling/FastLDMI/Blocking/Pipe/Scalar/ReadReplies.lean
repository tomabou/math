import FastLDMI.Blocking.Pipe.Scalar.FilterLoop

/-! Change the palette once per failed pair and stop at the first winning plan. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
open Control
variable {v m₀ : Bk} {r : Rp} {z : Pair} {j : Pick} {d₀ : PathLog I X K}
    {fl : FlatLog I X K} {job : DuelLog I X K} {p₀ : Pk} {s : Si} {g₀ : Fd}
variable {D : Type} {hs : List (Finset I)} {rs ys : List Rp}
local notation "Res" => Resolution D I K
local notation "Bids" => List (Bid D I K)
local notation "Doss" => Dossier I X K
local notation "Data" => List (BidEvent I X K D) × Doss
local notation "Layer" => Digest I X K

theorem fill_size (bs : List Bool) (rs : List Rp) :
    (fill bs rs).length ≤ bs.length := by
  induction bs generalizing rs with
  | nil => exact le_rfl
  | cons b bs ih => cases b <;> cases rs <;> simp [fill,ih]

theorem restoreMissing_size (es : List (StageEvent I P Q R)) (rs : List Rp) :
    (restoreMissing es rs).value.length ≤ es.length := by
  rw [restoreMissing_value]
  exact (fill_size ..).trans (List.length_filterMap_le ..)

def readReplies : (I → I) → Bids → List Rp → MM.Result (Res)
  | φ,[],_ =>
    ⟨⟨φ,none,[]⟩,test1+formNode 0+formNode 3+produce 1⟩
  | φ,bs,[] =>
    ⟨⟨φ,none,bs⟩,2*test1+formNode 0+formNode 3+produce 1⟩
  | φ,_::bs,.loss Z::rs =>
    let u := (coalesce w).run (φ,Z)
    let v := readReplies u.value bs rs
    ⟨v.value,2*readNode 2+readNode 1+callWith 2+u.cost+callWith 3+v.cost+produce 1⟩
  | φ,b::bs,.win p::_ =>
    ⟨⟨φ,some (b,p),bs⟩,2*readNode 2+readNode 1+formNode 2+formNode 1+formNode 3+produce 1⟩

theorem readReplies_value (φ : I → I) (bs : Bids) (rs : List Rp) :
    (readReplies w φ bs rs).value = applyReplies w.T φ bs rs := by
  induction rs generalizing φ bs with
  | nil => cases bs <;> rfl
  | cons r rs ih =>
    cases bs <;> cases r <;> simp only [readReplies,applyReplies,Program.value,ih]

theorem readReplies_cost (φ : I → I) (bs : Bids) (rs : List Rp) :
    (readReplies w φ bs rs).cost ≤ rs.length*(700*w.size)+20 := by
  have p := w.positive
  induction rs generalizing φ bs with
  | nil => cases bs <;> simp only [readReplies] <;> scalar_charges
  | cons r rs ih =>
    cases bs with
    | nil => simp only [readReplies];scalar_charges
    | cons b bs =>
      cases r with
      | win => simp only [readReplies,List.length_cons,Nat.add_mul,one_mul];scalar_charges
      | loss Z =>
        have k := (coalesce w).run_time (φ,Z)
        specialize ih ((coalesce w).run (φ,Z)).value bs
        simp only [readReplies,List.length_cons,Nat.add_mul,one_mul];scalar_charges

def resolveFinal (bs : Bids) (es : List (BidEvent I X K D)) (rs : List Rp) :=
  let u := restoreMissing es rs
  let v := readReplies w w.plan.base bs u.value
  MM.Result.mk v.value (callWith 2+u.cost+fields 2+callWith 3+v.cost+produce 1)

theorem resolveFinal_value (bs : Bids) (es : List (BidEvent I X K D)) (rs : List Rp) :
    (resolveFinal w bs es rs).value =
      applyReplies w.T w.plan.base bs (fill (es.filterMap present) rs) := by
  simp only [resolveFinal,restoreMissing_value,readReplies_value]

theorem resolveFinal_cost (bs : Bids) (es : List (BidEvent I X K D)) (rs : List Rp) :
    (resolveFinal w bs es rs).cost ≤ es.length*(750*w.size)+80 := by
  have p := w.positive
  have t := restoreMissing_cost es rs
  have k := readReplies_cost w w.plan.base bs (restoreMissing es rs).value
  have h := Nat.mul_le_mul_right (700*w.size) (restoreMissing_size es rs)
  have b := Nat.mul_le_mul_left es.length (show 50 ≤ 50*w.size by omega)
  rw [show 750 = 700+50 by decide,Nat.add_mul,Nat.mul_add]
  simp only [resolveFinal]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
