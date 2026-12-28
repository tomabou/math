import GMP.Panels.Thick.Worklist

/-!
# Cost of the off-path visits

The dynamic worklist is used in the input order. The bound
follows from the sum of the counts at the leaders.
-/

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



def unit (r : Input) (p : ℕ) : Table × ℕ := ((r,groups r),p)
def point (r : Input) (p : ℕ) := start (unit r p)
def gifts (r : Input) (p : ℕ) : Pair := (point r p).1.2
def ticket (r : Input) (p : ℕ) := Offering.ask (setup (unit r p))

variable {fee cost : ℕ → ℕ}
attribute [local irreducible] Navigation.work start fetch vote groups FrozenChart.pairs advise Buckets.count

theorem Turn.ne {r : Input} (turn : Turn h Q r i d) : ready (plan r i) := by
  rw [ready,turn.code]
  exact (cid_pos h.family k d).ne'

theorem Turn.fits {r : Input} (turn : Turn h Q r i d) :
    Offering.size (setup (unit r i)) = sizeAt r i := by
  change Buckets.size (groups r) (listing r).size (plan r i).2.1.1 = _
  rw [turn.code]; exact turn.count

theorem Turn.arg (turn : Turn h Q env p.val d) :
    ticket env p.val = submit (header n m,table) h L P d Q (Offering.branch env (h.CutId d)) := by
  change ((header n m,table),((n,m),(plan env p.val).2.1),(a.rows,P),L,
    Offering.branch env (plan env p.val).2.1.1) = _
  rw [turn.code]; rfl

theorem Turn.solve (turn : Turn h Q env p.val d) (ok : Cert) (solved : Navigation.Solves fee) :
    let q := ticket env p.val
    (work q).1.1 = q ∧ Complete h d Q (Offering.branch env (h.CutId d)) (work q).1.2 ∧
    (work q).2 ≤ fee n * (sizeAt env p.val+1) := by
  have len : (Offering.branch env (h.CutId d)).size = sizeAt env p.val := by
    rw [Offering.branch,Buckets.select,Stream.size_tabulate,turn.count]
  rw [turn.arg,← len]
  exact solved ok.base turn.valid ok.lit turn.used ok.jumps turn.read

theorem Correct.point_time (ok : Cert) (solved : Navigation.Solves fee) (pay : Pay fee cost)
    (p : Fin X.size) :
    (point env p.val).2 ≤ cost n * (sizeAt env p.val+1) := by
  refine pay n (sizeAt env p.val) (unit env p.val) rfl ?_
  intro go
  obtain ⟨d,u⟩ := ok.prepared (p := p) go
  obtain ⟨back,_,amt⟩ := u.solve ok solved
  exact ⟨u.fits,back,amt⟩

theorem Correct.done (ok : Cert) (solved : Navigation.Solves fee) (p : Fin X.size) :
    (point env p.val).1.1 = (env,groups env) ∧
      Proved h Q env p.val (gifts env p.val) := by
  have idle' (no : ¬ready (plan env p.val)) :
      (point env p.val).1 = ((env,groups env),(plan env p.val).2.2) :=
    (idle (unit env p.val) no).1
  have active' (d : ℕ) (turn : Turn h Q env p.val d) :
      (point env p.val).1 = ((env,groups env),
        send (plan env p.val) (n,m) (work (ticket env p.val)).1.2) :=
    (Offering.active (unit env p.val) turn.ne (turn.solve ok solved).1).1
  refine ⟨?_,fun no => congrArg Prod.snd (idle' no),?_⟩
  · by_cases go : ready (plan env p.val)
    · obtain ⟨d,u⟩ := ok.prepared go
      exact congrArg Prod.fst (active' _ u)
    exact congrArg Prod.fst (idle' go)
  intro d turn
  exact ⟨_,(turn.solve ok solved).2.1,congrArg Prod.snd (active' _ turn)⟩

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


open GMP.Structures.Generation

def lengthCode : Formula Bit (fun z : Table => (listing z.1).size) := by
  unfold listing
  fixed_formula

theorem pairScalar : Scalar Bit Pair := by certify_cost

def fillAll (z : Table) : Run (Table × Array Pair) :=
  Cost.bind (lengthCode.run z) fun n => fill start (noneHere,noneHere) (n,z)

theorem fillChecked : Checked Bit fillAll := by
  have swap : Move Bit (fun z : Table × ℕ => (z.2,z.1)) := by certify_cost
  exact .bind lengthCode.check (.input swap (fill_checked pairScalar checkedStart _))

def sendAll (r : Input) : Run (Input × Array Pair) :=
  Cost.bind (GMP.Reduction.ArrayCode.keep r (arrange.run r)) fun z =>
    let u := fillAll z
    ((u.1.1.1,u.1.2),u.2)

theorem allChecked : Checked Bit sendAll :=
  arrange.checked.pipe (Checked.output fillChecked
    (q := fun z : Table × Array Pair => (z.1.1,z.2)) (by certify_cost))

attribute [local irreducible] start arrange lengthCode

theorem sentAll (r : Input) :
    let t := (r,groups r)
    let n := (listing r).size
    let b := fill start (noneHere,noneHere) (n,t)
    (sendAll r).1 = (b.1.1.1,b.1.2) ∧
    (sendAll r).2 = (arrange.run r).2 + (lengthCode.run t).2 + b.2 + 2 := by
  simp only [sendAll,GMP.Reduction.ArrayCode.keep,Cost.bind,arrange.value,
    fillAll,lengthCode.value]
  exact ⟨trivial,by omega⟩

end GMP.Panels.Thick.Offering

namespace GMP.Panels.Thick.Offering

open GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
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



open GMP.Structures.Generation GMP.Near.Micro

variable {fee cost : ℕ → ℕ}
attribute [local irreducible] Navigation.work start fetch vote arrange lengthCode groups FrozenChart.pairs

theorem Correct.round (ok : Cert) (solved : Navigation.Solves fee) (pay : Pay fee cost) :
    let u := sendAll env
    u.1.1 = env ∧ Reads u.1.2 X.size (gifts env) ∧
    u.2 ≤ (arrange.run env).2 + (lengthCode.run (env,groups env)).2 +
      (3+7*X.size+cost n*(X.size+X.size)) + 2 := by
  let t := (env,groups env)
  have read (p : ℕ) (hp : p < X.size) :
      (start (t,p)).1 = (t,gifts env p) := Prod.ext (ok.done solved ⟨p,hp⟩).1 rfl
  obtain ⟨e,u,hp⟩ := Stream.generated (noneHere,noneHere) read
  have small (p : ℕ) (hp : p < X.size) :
      (start (t,p)).2 ≤ cost n * (Buckets.count lanes X.size p+1) :=
    ok.point_time solved pay ⟨p,hp⟩
  have j := (Stream.sum_bound small).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Buckets.cost_bound lanes X.size) X.size))
  obtain ⟨v,price⟩ := sentAll env
  dsimp only
  rw [v,price]
  refine ⟨congrArg Prod.fst e,u,?_⟩
  have k := hp.trans (Nat.add_le_add_left j _)
  change (arrange.run env).2 + (lengthCode.run t).2 +
    (GMP.Structures.Generation.fill start (noneHere,noneHere) (X.size,t)).2+2 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add_left k _) _

def PackedCost (cost : ℕ → ℕ) :=
  ∀ {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {x : Node n m} {Q : UMP.Selection m}
      {T U : Sparse} {X : Array ℕ} {V : Report}
      {D : Decoder.Schedule X.size (Q ∩ h.pairs i)},
    Correct h L P i Q x T U X V D →
    let r := exampleAt h L P i Q x T U X V
    let u := sendAll r
    u.1.1 = r ∧ Reads u.1.2 X.size (gifts r) ∧
    (∀ p : Fin X.size, Proved h Q r p.val (gifts r p.val)) ∧ u.2 ≤ cost n*(X.size+1)

theorem pack_cost : ∃ fee, Poly Time.width fee ∧ PackedCost fee := by
  obtain ⟨u,up,solved⟩ := Navigation.solve
  obtain ⟨r,rp,pay⟩ := priced up
  obtain ⟨B,⟨c,e,p⟩,a⟩ := arrange.time
  obtain ⟨k,body⟩ := lengthCode.bounded
  have w := ((Poly.const Time.width c).mul (((depth_small id).plus 1).power e))
  refine ⟨_,((w.add (rp.times 2)).plus k).plus 12,?_⟩
  intro n m k' i G s t a₀ h L P x Q T U X V D ok
  obtain ⟨first,second,charged⟩ := ok.round solved pay
  refine ⟨first,second,fun j => (ok.done solved j).2,charged.trans ?_⟩
  let z := exampleAt h L P i Q x T U X V
  have av := (a z).trans (Nat.mul_le_mul_right _ (p z))
  change (arrange.run z).2 ≤ c*(Navigation.depth n+1)^e*(X.size+1) at av
  have co := body (z,groups z)
  change (arrange.run z).2 + (lengthCode.run (z,groups z)).2 +
    (3+7*X.size+r n*(X.size+X.size)) + 2 ≤
    (c*(Navigation.depth n+1)^e+r n*2+k+12)*(X.size+1)
  simp only [Nat.add_mul,Nat.mul_succ,Nat.mul_add,Nat.mul_assoc] at av ⊢
  omega

end GMP.Panels.Thick.Offering
