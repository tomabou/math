import GMP.Panels.Thick.Dispatch

/-!
# An array of original positions in an occupied shell

Each record carries a bit of the cofactor, a reference to the
anchor and a reader. A witness for a focus query may be attached.
No aggregate work is charged to a future lookup.
-/

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


abbrev Details := (ℕ × ℕ) × ℕ × ℕ × ℕ
abbrev Entry := ℕ × Bit × Details × Paper
abbrev Roll := Array Entry

def blank (x : ℕ) : Entry := (x,0,((0,0),0,0,0),noneHere)

def info (x : Input) : Details :=
  ((x.1.2.1.2.1,x.2.2.1),x.2.2.2.2.2.2,x.1.2.1.2.2,(listing x).size)

def make (x : Input) (A : Array Pair) (i : ℕ) : Entry :=
  (vertex (listing x) i,x.2.2.2.1[i]?.getD 0,info x,
    single (A[i/2]?.getD (noneHere,noneHere)) (decide (i%2 = 1)))

def ballots (x : Input) (A : Array Pair) :=
  Stream.tabulate (2*(listing x).size) (make x A)

theorem scalarEntry : Scalar Bit Entry := by certify_cost
theorem cellEntry : Cell Bit Entry := .scalar scalarEntry

def publish : Linear (fun _ : Input × Array Pair => 0) (fun z => 2*(listing z.1).size)
    (fun z => ballots z.1 z.2) := by
  refine Stream.enumerate scalarEntry (blank 0) (w := fun _ : Input × Array Pair => 0)
    (n := fun z => 2*(listing z.1).size) (f := fun z => make z.1.1 z.1.2 z.2)
    (.fixed _ ?_) (.fixed _ ?_)
  · unfold listing; fixed_formula
  unfold make vertex info single listing noneHere
  fixed_formula

def memory (r : Input) : Run (Input × Roll) :=
  Cost.bind (sendAll r) fun z => GMP.Reduction.ArrayCode.keep z.1 (publish.run z)

theorem memoryChecked : Checked Bit memory :=
  allChecked.pipe (Checked.output publish.checked (q := fun z => (z.1.1,z.2)) (by certify_cost))

attribute [local irreducible] sendAll publish

theorem memory_spec (r : Input) (ok : (sendAll r).1.1 = r) :
    (memory r).1 = (r,ballots r (sendAll r).1.2) ∧
    (memory r).2 = (sendAll r).2 + (publish.run (sendAll r).1).2 + 1 := by
  simp only [memory,GMP.Reduction.ArrayCode.keep,Cost.bind,publish.value,ok,and_self]

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}

variable {U : Sparse} {V : Report} {p : Fin X.size} {e₁ : ℕ}
local notation "env" => exampleAt h L P i Q x table U X V
local notation "lanes" => tag env
local notation "Cert" => Correct h L P i Q x table U X V E₁



open Decoder

def record (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (x y : Node n m) (u : ℕ) : Details :=
  ((h.CutId i,num x),num y,h.target i Q,u)

structure Tells (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (x : Node n m) (u : ℕ) (z : Entry) : Prop where
  point : ∃ y ∈ h.cluster i Q, z.1 = num y ∧ z.2.1 = h.beta i Q y
  detail : ∃ y, h.Readable i Q y ∧ z.2.2.1 = record h i Q x y u
  booked : Booked h i Q x z.2.2.2

structure Forecast (h : FrozenChart G s t k a) (i : ℕ) (Q : UMP.Selection m)
    (x : Node n m) (u : ℕ) (A : List Entry) : Prop where
  length : A.length = 2*u
  fresh : (A.map Prod.fst).Nodup
  tells : ∀ z ∈ A, Tells h i Q x u z
  inside : ∀ y ∈ h.cluster i Q, ∃ z ∈ A, z.1 = num y
  absent : ∀ {j f}, Site h i x j → (∀ z ∈ A, z.2.2.2.1 ≠ (h.CutId j,f)) →
    h.Factor j Q f none

variable {A : Array Pair}

theorem read_single (r : Input) (ok : Structures.Generation.Reads A X.size (gifts r))
    (p : Fin X.size) (b : Bool) :
    (make r A (number (p,b)).val).2.2.2 = single (gifts r p.val) b := by
  change single (A[(2*p.val+b.toNat)/2]?.getD _) (decide ((2*p.val+b.toNat)%2 = 1)) = _
  have bound : b.toNat < 2 := by cases b <;> decide
  rw [show (2*p.val+b.toNat)/2=p.val by omega,ok.2 _ p.isLt,
    show (2*p.val+b.toNat)%2=b.toNat by omega]
  cases b <;> rfl

theorem Correct.point_eq (ok : Cert) (A : Array Pair) (p : Fin (2*X.size)) :
    (make env A p.val).1 = num (E₁.node n p) := vertex_eq ok.ids n p

theorem Correct.tells (ok : Cert)
    (read : Structures.Generation.Reads A X.size (gifts env))
    (done : ∀ p : Fin X.size, Proved h Q env p.val (gifts env p.val)) (p : Fin (2*X.size)) :
    Tells h i Q x X.size (make env A p.val) := by
  refine ⟨⟨_,E₁.member h p,ok.point_eq A p,bit_eq ok.ids ok.full.bits p⟩,?_,?_⟩
  · obtain ⟨y,m,t⟩ := ok.full.reads
    refine ⟨y,m,?_⟩
    change ((h.CutId i,num x),V.2.2.2,h.target i Q,X.size) = _
    rw [t]; rfl
  obtain ⟨⟨j,b⟩,rfl⟩ := number_bijective.2 p
  rw [read_single env read]
  exact (done j).booked ok b

theorem Correct.forecast (ok : Cert)
    (read : Structures.Generation.Reads A X.size (gifts env))
    (done : ∀ p : Fin X.size, Proved h Q env p.val (gifts env p.val)) :
    Forecast h i Q x X.size (ballots env A).toList := by
  rw [ballots,Stream.tabulate,Array.toList_ofFn]
  change Forecast _ _ _ _ _ (List.ofFn (fun p : Fin (2*X.size) => make env A p.val))
  constructor
  · exact List.length_ofFn
  · rw [List.map_ofFn,List.nodup_ofFn]
    intro p q eq
    exact E₁.node_inj n (Names.injective ((ok.point_eq A p).symm.trans
      (eq.trans (ok.point_eq A q))))
  · intro z mz
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp mz
    exact ok.tells read done p
  · intro y my
    obtain ⟨p,rfl⟩ := (E₁.covers h y).mp my
    exact ⟨_,List.mem_ofFn.mpr ⟨p,rfl⟩,ok.point_eq A p⟩
  intro j f site no
  apply ok.no_offer done site
  rintro p ⟨b,eq⟩
  exact no _ (List.mem_ofFn.mpr ⟨number (p,b),rfl⟩)
    ((congrArg Prod.fst (read_single env read p b)).trans eq)

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


abbrev Send := Call × Sparse × ℕ

def combineReport (v : Send) : Run Input :=
  let w := frame work (v.2,v.1)
  ((w.1.2.1,w.1.1.1,w.1.1.2,w.1.2.2),w.2)

def blast (v : Send) : Run (Send × Roll) :=
  Cost.bind (combineReport v) fun x =>
  let r := memory x
  (((r.1.1.1,r.1.1.2.1,r.1.1.2.2.1),r.1.2),r.2)

theorem checkedCombine : Checked Bit combineReport := by
  certify_cost [checkedWork]

theorem checkedBlast : Checked Bit blast :=
  checkedCombine.pipe (Checked.output memoryChecked
    (q := fun r : Input × Roll => ((r.1.1,r.1.2.1,r.1.2.2.1),r.2)) (by certify_cost))

def resolved (v : Send) : Input := (v.1,v.2.1,v.2.2,(work v.1).1.2)

attribute [local irreducible] Navigation.work memory
theorem blast_eq (v : Send) (back : (work v.1).1.1 = v.1)
    (ok : (memory (resolved v)).1.1 = resolved v) :
    (blast v).1 = (v,(memory (resolved v)).1.2) ∧
    (blast v).2 = (work v.1).2 + (memory (resolved v)).2 + 1 := by
  have a : combineReport v = (resolved v,(work v.1).2) := by
    simp only [combineReport,frame,back,resolved]
  rw [blast,a,Cost.bind]
  dsimp only
  rw [ok]
  exact ⟨rfl,rfl⟩

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed GMP.Search.Cuts.Family Function

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
variable {u₀ v₀ H : ℕ} {table : Sparse} {test : ℕ → Bool}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Navigation
variable {X : Array ℕ} {Y : Array Bit} {Z₀ : ℕ} {idx : ℕ} {p₁ : Fin m}
  {E₁ : Decoder.Schedule X.size (Q ∩ h.pairs i)}

variable {U : Sparse} {V : Report} {p : Fin X.size} {e₁ : ℕ}
local notation "env" => exampleAt h L P i Q x table U X V
local notation "lanes" => tag env
local notation "Cert" => Correct h L P i Q x table U X V E₁



open GMP.Near.Micro

attribute [local irreducible] Navigation.work start arrange publish memory sendAll blast

theorem constant_price : ∃ c, ∀ (r : Input) (A : Array Pair),
    (publish.run (r,A)).2 ≤ c * ((listing r).size+1) := by
  obtain ⟨B,⟨c,e,p⟩,h⟩ := publish.time
  refine ⟨c*2,fun r A => ?_⟩
  have b := (h (r,A)).trans (Nat.mul_le_mul_right _ (p (r,A)))
  simp only [Nat.zero_add,one_pow,Nat.mul_one] at b
  exact b.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))

def Produces (fee : ℕ → ℕ) :=
  ∀ {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {x : Node n m} {Q : UMP.Selection m}
      {T U : Sparse} {X : Array ℕ},
    Base h L P → Jumps h (Navigation.depth n) T → Navigation.Dated h U →
    h.family.keep k i → h.Illuminated Q → h.used Q i →
    (h.visible i Q).coeff x ≠ 0 → Decoder.Recorded (Q ∩ h.pairs i) X →
    let z : Send := (submit (header n m,T) h L P i Q X,U,num x)
    let r := blast z
    r.1.1 = z ∧ Forecast h i Q x X.size r.1.2.toList ∧
      r.2 ≤ fee n*(X.size+1)

theorem products : ∃ fee, Poly Time.width fee ∧ Produces fee := by
  obtain ⟨f,fp,workOK⟩ := Navigation.solve
  obtain ⟨g,gp,memOK⟩ := pack_cost
  obtain ⟨c,price⟩ := constant_price
  refine ⟨_,((fp.add gp).plus c).plus 2,?_⟩
  intro n m k i G s t a h L P x Q T U X base jump dates hi lit used vis recX
  let call := submit (header n m,T) h L P i Q X
  let z : Send := (call,U,num x)
  let r := resolved z
  obtain ⟨back,good,cost⟩ := workOK base hi lit used jump recX
  obtain ⟨D,read⟩ := recX.schedule
  have ok : Correct h L P i Q x T U X (work call).1.2 D :=
    ⟨⟨hi,(mem_inter.mp (h.projection (h.visible_iff.mp vis).1).2.1).1,
    jump,read⟩,base,dates,recX,good,lit,vis⟩
  obtain ⟨ret,sheets,done,amount⟩ := memOK ok
  obtain ⟨result,charge⟩ := memory_spec r ret
  have m : (memory r).1.1 = r := congrArg Prod.fst result
  obtain ⟨out,paid⟩ := blast_eq z back m
  change (blast z).1.1 = z ∧ Forecast h i Q x X.size (blast z).1.2.toList ∧
    (blast z).2 ≤ (f n+g n+c+2)*(X.size+1)
  rw [out,paid]
  refine ⟨rfl,?_,?_⟩
  · change Forecast _ _ _ _ _ (memory r).1.2.toList
    rw [result]
    exact ok.forecast sheets done
  have pub := price r (sendAll r).1.2
  have eq : (sendAll r).1 = (r,(sendAll r).1.2) := Prod.ext ret rfl
  change (sendAll r).2 ≤ _ at amount
  change (work z.1).2 ≤ _ at cost
  change (publish.run (r,(sendAll r).1.2)).2 ≤ c*(X.size+1) at pub
  rw [charge,eq]
  simp only [Nat.add_mul]
  omega

end GMP.Panels.Thick.Offering
