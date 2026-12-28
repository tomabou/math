import GMP.Panels.Thick.Jobs

/-!
# Collecting the change set

Traverse the chronological tape in a single pass and collect
the arrays produced at each position. The sum of the lengths is
bounded by the cardinality of the actual change set.
-/

namespace GMP.Panels.Thick.Census

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
variable {W : Type} {get : Shelf.Get W}


abbrev Plant (W : Type) := Screen × Stage W

def scan (get : Shelf.Get W) (z : Plant W × ℕ) : Run (Plant W × Offering.Roll) :=
  Cost.bind (ticketCode.run (z.1.1,z.2)) fun a =>
    let u := frame (dispatch get) (z.1.1,z.1.2,a)
    (((u.1.1,u.1.2.1),u.1.2.2),u.2)

theorem checkedScan (get : Shelf.Get W) : Checked Bit (scan get) := by
  have a := Expr.input (p := fun z : Plant W × ℕ => (z.1.1,z.2)) (by certify_cost)
    ticketCode.check
  have b := Checked.output (Checked.frame (W := Screen) (checkedDispatch get))
    (q := fun u => ((u.1,u.2.1),u.2.2)) (by certify_cost)
  exact .bind a (Checked.input
    (p := fun z : (Plant W × ℕ) × Job => (z.1.1.1,z.1.1.2,z.2)) (by certify_cost) b)

def produce (get : Shelf.Get W) := Stream.gather (scan get) (Offering.blank 0)
theorem checkedProduce (get : Shelf.Get W) : Checked Bit (produce get) :=
  Stream.gather_checked scalarEntry _ (checkedScan get)

attribute [local irreducible] dispatch ticketCode

theorem projected (get : Shelf.Get W) (x : Plant W) (i : ℕ) :
    let v := dispatch get (x.2,ticket (x.1,i))
    (scan get (x,i)).1 = ((x.1,v.1.1),v.1.2) ∧
    (scan get (x,i)).2 = (ticketCode.run (x.1,i)).2 + v.2 + 1 := by
  simp only [scan,Cost.bind,ticketCode.value,frame,and_self]

theorem price {n q d : ℕ} {z : Plant W} {F : ℕ → Offering.Roll}
    (back : ∀ i < n, (scan get (z,i)).1 = (z,F i))
    (cost : ∀ i < n, (scan get (z,i)).2 ≤ d*((F i).size+1))
    (short : n ≤ 3*q) (small : (Stream.joined F n).length ≤ 4*q) :
    let y := produce get (n,z)
    y.1.1 = z ∧ y.1.2.toList = Stream.joined F n ∧ y.2 ≤
      (7*d+93)*(q+1) := by
  obtain ⟨r,e,b⟩ := Stream.gathered (Offering.blank 0) back
  refine ⟨r,e,b.trans ?_⟩
  have time (i) (hi : i < n) : (scan get (z,i)).2+10*(F i).size ≤
      (d+10)*((F i).size+1) := by
    have z := cost i hi
    rw [Nat.add_mul];omega
  have amt := Stream.sum_bound (v := fun i => (F i).size) time
  rw [← Stream.joined_length] at amt
  have a := amt.trans (Nat.mul_le_mul_left _ (show (Stream.joined F n).length+n ≤ 7*q by omega))
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at a ⊢
  rw [Nat.mul_left_comm d 7 q] at a
  omega

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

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
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}
variable {J₀ : h.Peak} {busy : 0 < B.count (.inl J)}
  {D₀ : Navigation.Atlas} {p₁ : Fin m} {e₁ : Stamp h} {U : Commit.Ledger}
  {X : Array ℕ} {fee cost : ℕ → ℕ}
open GMP.Near.Micro



def plant (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) (w : W) (D : Navigation.Atlas)
    (U : Commit.Ledger) (A : Axis.Tape) : Plant W :=
  (screen h U A,stage h L P w D)

local notation "site" => plant h L P w₀ D₀ U A

attribute [local irreducible] dispatch scan ticketCode produce

theorem scan_ok (old : B.LedgerOK true U) (base : Base h L P)
    (kit : Navigation.Built h D₀) (kn : Shelf.Knows h ask w₀ c₀)
    (p : Fulfilled ask c₀ fee) {c : ℕ} (look : ∀ z, (ticketCode.run z).2 ≤ c)
    (v : valid B e₁) (m : Marked h (read k A i) e₁) :
    let t := scan ask (site,i)
    t.1.1 = site ∧ Delivery B e₁ t.1.2.toList ∧ t.2 ≤
      (fee n + c + 1)*(t.1.2.size+1) := by
  have e : ticket (site.1,i) = job B e₁ := ticket_eq old m
  obtain ⟨back,info,amount⟩ := p base kit kn v
  obtain ⟨f,g⟩ := projected ask site i
  rw [e] at f g
  dsimp only
  rw [f,g]
  refine ⟨Prod.ext rfl back,info,?_⟩
  let u := dispatch ask (site.2,job B e₁)
  change u.2 ≤ fee n * (u.1.2.size+1) at amount
  have a := look (site.1,i)
  change _ + u.2 + 1 ≤ (fee n+c+1)*(u.1.2.size+1)
  have b : c ≤ c*(u.1.2.size+1) := by rw [Nat.mul_succ];omega
  simp only [Nat.add_mul,one_mul]
  omega

def PrintedIn (ask : Shelf.Get W) (c : ℕ) (fee : ℕ → ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {B : h.Bag} {w : W} {D : Navigation.Atlas}
      {U : Commit.Ledger} {A : Axis.Tape},
    Base h L P → Navigation.Built h D → Shelf.Knows h ask w c →
    B.LedgerOK true U → Grid B B.days A →
    let z := plant h L P w D U A
    let r := produce ask (B.days*stride k,z)
    r.1.1 = z ∧ Printed B r.1.2.toList ∧ r.2 ≤ fee n * (B.days*(k+1)+1)

theorem printed_in (ask : Shelf.Get W) (c : ℕ) :
    ∃ fee, Poly Time.width fee ∧ PrintedIn ask c fee := by
  obtain ⟨f,fp,works⟩ := orders ask c
  obtain ⟨b,p⟩ := ticketCode.bounded
  refine ⟨_,((Poly.const _ 7).mul ((fp.plus b).plus 1)).plus 93,?_⟩
  intro n m k G s t a h L P B w D U A base kit know old g
  let z := plant h L P w D U A
  let F := fun i => (scan ask (z,i)).1.2
  have ready : Publishes B A F := fun _ _ _ v m =>
    (scan_ok old base kit know works p v m).2.1
  have all := print g ready
  have back (i) (hi : i < B.days*stride k) : (scan ask (z,i)).1 = (z,F i) := by
    obtain ⟨_,v,m⟩ := g.covers i hi
    exact Prod.ext (scan_ok old base kit know works p v m).1 rfl
  have charge (i) (hi : i < B.days*stride k) :
      (scan ask (z,i)).2 ≤ (f n+b+1)*((F i).size+1) := by
    obtain ⟨_,v,m⟩ := g.covers i hi
    exact (scan_ok old base kit know works p v m).2.2
  have short : B.days*stride k ≤ 3*(B.days*(k+1)) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold stride;omega)
  obtain ⟨ret,same,pay⟩ := price back charge short all.length
  exact ⟨ret,same.symm ▸ all,pay⟩

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
variable {W : Type} {get : Shelf.Get W}


variable {E : Type}

abbrev Archive (W E : Type) := Today W Navigation.Atlas E
abbrev Rest (W E : Type) :=
  W × Maxima.Table × Commit.Policy × (Search.Frozen.Grid × Commit.Ledger) ×
    Array Bool × Stack.Buffer × ℕ × E

def limits (p : Archive W E) :=
  let k := p.2.1.1.1.1.2-1
  (k,p.2.2.2.1*stride k)

def limitsCode (W E : Type) : Formula Bit (limits (W := W) (E := E)) := by
  unfold limits stride; fixed_formula

def separateAt (v : Archive W E × ℕ × ℕ) : Rest W E × ℕ × Plant W :=
  let q := v.1.2.1
  let d := v.1.1.2
  let s := q.1.1.2.1
  let extra : Rest W E :=
    (v.1.1.1.2,d.2.2.1,q.1.1.1,(s.2.1,s.2.2.2),q.1.2,q.2,v.1.2.2.2)
  let data : Screen := ((s.1,s.2.2.1),v.2.1,v.1.2.2.1)
  let chart : Host := ((d.1,d.2.1),d.2.2.2,v.1.1.1.1)
  (extra,v.2.2,data,chart,q.1.1.2.2)

def assembleAt (v : Rest W E × Plant W × Offering.Roll) : Archive W E × Offering.Roll :=
  let e := v.1
  let t := v.2.1.1
  let x := v.2.1.2.1
  let c := e.2.2.2
  let d : Navigation.Atlas := (x.1.1,x.1.2,e.2.1,x.2.1)
  let a : Plugs.Source W := (x.2.2,e.1)
  let s : Delta.Sheet := (t.1.1,c.1.1,t.1.2,c.1.2)
  let q : Delta.Room W := (((e.2.2.1,s,v.2.1.2.2),c.2.1),c.2.2.1)
  (((a,d),q,t.2.2,c.2.2.2),v.2.2)

def rolling (get : Shelf.Get W) (v : Archive W E) : Run (Archive W E × Offering.Roll) :=
  Cost.bind ((limitsCode W E).run v) fun p =>
    let u := frame (produce get) (separateAt (v,p))
    (assembleAt u.1,u.2)

theorem checkedRolling (get : Shelf.Get W) (E : Type) :
    Checked Bit (rolling get (E := E)) := by
  have a : Move Bit (separateAt (W := W) (E := E)) := by unfold separateAt;certify_cost
  have b : Move Bit (assembleAt (W := W) (E := E)) := by unfold assembleAt;certify_cost
  exact .bind (limitsCode W E).check (.output (.input a (.frame (checkedProduce get))) b)

def focus (v : Archive W E) := (separateAt (v,limits v)).2
attribute [local irreducible] limitsCode produce

theorem rolling_exact (get : Shelf.Get W) (v : Archive W E)
    (back : (produce get (focus v)).1.1 = (focus v).2) :
    (rolling get v).1 = (v,(produce get (focus v)).1.2) ∧
    (rolling get v).2 = ((limitsCode W E).run v).2 + (produce get (focus v)).2 + 1 := by
  let q := separateAt (v,limits v)
  have join (a : Offering.Roll) :
      assembleAt (q.1,(focus v).2,a) = (v,a) := rfl
  rw [rolling,Cost.bind,(limitsCode W E).value,frame]
  change assembleAt (q.1,(produce get (focus v)).1) = _ ∧ _ = _
  rw [← Prod.eta (produce get (focus v)).1,back,join]
  exact ⟨rfl,rfl⟩

end GMP.Panels.Thick.Census

namespace GMP.Panels.Thick.Census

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
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

open GMP.Panels.Thick.Offering GMP.Panels.FrozenChart.Scene.Day GMP.Queries.Tracks
variable {A : Axis.Tape} {r₀ s₀ : ℕ} {u₀ v₀ : h.Tile} {q₀ : Delta.Room W}
variable {J₀ : h.Peak} {busy : 0 < B.count (.inl J)}
  {D₀ : Navigation.Atlas} {p₁ : Fin m} {e₁ : Stamp h} {U : Commit.Ledger}
  {X : Array ℕ} {fee cost : ℕ → ℕ}
open GMP.Near.Micro



def Prints (ask : Shelf.Get W) (c : ℕ) (E : Type) (fee : ℕ → ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {B : h.Bag} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
      {D : Navigation.Atlas} {A : Axis.Tape} {q : Delta.Room W},
    Base h L P → Navigation.Built h D → T.Travels true B ℓ → T.Recorded B.days A →
    Delta.State B true ask c q → ∀ (w : W) (e : E),
    let z : Archive W E := ((h.stems L a.rows P w,D),q,A,B.days,e)
    let r := rolling ask z
    r.1.1 = z ∧ Printed B r.1.2.toList ∧ r.2 ≤ fee n * (B.days*(k+1)+1)

attribute [local irreducible] rolling produce limitsCode

theorem prints (ask : Shelf.Get W) (c : ℕ) (E : Type) :
    ∃ fee, Poly Time.width fee ∧ Prints ask c E fee := by
  obtain ⟨u,up,v⟩ := printed_in ask c
  obtain ⟨j,r⟩ := (limitsCode W E).bounded
  refine ⟨_,(up.plus j).plus 1,?_⟩
  intro n m k G s t a h L P B T ℓ D A q base kit hist rec state w e
  let z : Archive W E := ((h.stems L a.rows P w,D),q,A,B.days,e)
  obtain ⟨U,L',w',d,eq,_,kn,ok,_⟩ := state.1
  have f : focus z = (B.days*stride k,plant h L P w' D U A) := by
    rcases q with ⟨q,b⟩
    dsimp only at eq
    subst q
    rfl
  obtain ⟨back,data,amt⟩ := v base kit kn ok (survey hist rec)
  rw [← f] at back data amt
  obtain ⟨val,due⟩ := rolling_exact ask z (by rw [f];rw [f] at back;exact back)
  change (rolling ask z).1.1 = z ∧ Printed B (rolling ask z).1.2.toList ∧
      (rolling ask z).2 ≤ (u n+j+1)*(B.days*(k+1)+1)
  rw [val,due]
  refine ⟨rfl,data,?_⟩
  have := r z
  have cap : j ≤ j*(B.days*(k+1)+1) := by rw [Nat.mul_succ];omega
  simp only [Nat.add_mul,one_mul]
  omega

end GMP.Panels.Thick.Census
