import GMP.Panels.Thick.Issue
import GMP.Panels.Thick.Near

/-!
# Charging the daily archive

The static atlas fixes the depth and, in the near case, supplies the
power of two used as radix. The build pass enumerates precisely the
log of changed original positions, resolves its two associated indices
and the turning table, and reads the current endpoints. Its charge is
linear in one plus the number of positions on the pivot tape, up to
the displayed radix and a fixed power of the logarithm.
-/

namespace GMP.Panels.Thick.Measure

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

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Dial} {M : Scan} {z₁ z₂ : Plugs.Units}


def configure (flag : Bool) (D : Navigation.Atlas) : Dial :=
  let H := D.1.1
  let N := D.1.2
  let power := (H/12-1)/8+1
  (N,H,if flag then (96,Near.Geo.read (D.2.2.1.1,power)) else (H,2))

def configureCode (flag : Bool) : Formula Bit (configure flag) := by
  cases flag <;> unfold configure <;> fixed_formula [Near.Geo.readFormula]

def setting (flag : Bool) (n m : ℕ) : Dial :=
  (span n m,Navigation.depth n,if flag then (96,Thick.radix n) else (Navigation.depth n,2))

def loadFactor (flag : Bool) (n : ℕ) := if flag then Thick.radix n else 1

attribute [local irreducible] Maxima.powers Navigation.oracle Near.Geo.read

theorem set_eq {D : Navigation.Atlas} (ok : Navigation.Built h D) (flag : Bool) :
    configure flag D = setting flag n m := by
  simp only [configure,ok.init,ok.fast,setting,Navigation.header]
  cases flag
  · simp only [Bool.false_eq_true,ite_false]
  simp only [ite_true]
  suffices e : Near.Geo.read ((oracle h).1,(Navigation.depth n/12-1)/8+1) = Thick.radix n by rw [e]
  simp only [Near.Geo.read,Navigation.oracle,Navigation.ranges,Maxima.prepare]
  have bound : (Navigation.depth n/12-1)/8+1 ≤ Navigation.depth n := by
    unfold Navigation.depth;omega
  rw [Maxima.powers_eq bound]
  unfold Thick.radix Navigation.depth
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 12),Nat.add_sub_cancel]

theorem set_legal (sh : Budget.Shape n m k) (flag : Bool) :
    Legal (setting flag n m) := by
  cases flag
  · exact ⟨Navigation.Cap sh,Navigation.Cap sh,show 0 < 2 by decide⟩
  exact ⟨Navigation.Cap sh,Digits.range_bound sh,Nat.pow_pos (by decide : 0 < 2)⟩

theorem set_scale (flag : Bool) (n m : ℕ) : scale (setting flag n m) = span n m := rfl

theorem set_height (flag : Bool) (n m : ℕ) :
    slices (setting flag n m) + depthD (setting flag n m) ≤ 120*(Time.width n+1) := by
  cases flag <;> simp only [slices,depthD,setting,Navigation.depth,ite_true,Bool.false_eq_true,ite_false] <;>
    omega

theorem load_positive (flag : Bool) (n : ℕ) : 0 < loadFactor flag n := by
  cases flag
  · exact Nat.zero_lt_one
  exact Nat.pow_pos (by decide : 0 < 2)

theorem set_level (flag : Bool) (n m : ℕ) :
    level (setting flag n m) ≤ 2*loadFactor flag n := by
  cases flag <;> simp only [setting,level,loadFactor,ite_true,Bool.false_eq_true,ite_false] <;>
    omega

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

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

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Dial} {M : Scan} {z₁ z₂ : Plugs.Units}


abbrev Edition := Dial × (Offering.Roll × Index.Book) × Scan

structure Authorized (flag : Bool) (B : h.Bag) (σ : ℕ → ℕ) (y : Edition) : Prop where
  configured : y.1 = setting flag n m
  book : y.2.1.2 = Index.index (span n m) y.2.1.1
  ready : Ready B σ y.2.1.1 y.1 y.2.2

theorem volume : Cell Bit Edition :=
  .pair (.scalar (by certify_cost))
    (.pair (.pair (.ref Offering.cellEntry) (.pair .sparse (.pair .sparse .sparse)))
      (.pair .sparse .sparse))
theorem press : Cell Bit Navigation.Atlas :=
  .pair (.scalar (by certify_cost)) (.pair .sparse
    (.pair (.pair .sparse (.pair .sparse .sparse)) .sparse))

abbrev Spare (W : Type) :=
  (ℕ × Tour.Points × (Library × Array Shell.Meta) × W) × Navigation.Atlas ×
    Delta.Room W × Axis.Tape × ℕ

abbrev Parcel (W E : Type) := Spare W × Delivery E × Scan
abbrev Acquired (W E : Type) := Census.Archive W E × Offering.Roll

def separate (z : Acquired W E₀ × Dial) : Spare W × Delivery E₀ :=
  let v := z.1.1
  let w := v.1.1.1
  let tail := v.2
  let saved : Spare W :=
    ((w.1.2,w.2.1.2,w.2.2,v.1.1.2),v.1.2,tail.1,tail.2.1,tail.2.2.1)
  (saved,z.2,z.1.2,(w.1.1,w.2.1.1),tail.2.2.2)

def unite (z : Parcel W E₀ × Index.Book) : Census.Archive W E₀ × Edition :=
  let v := z.1.1
  let w := z.1.2.1
  let q := w.2.2
  let s : Plugs.Source W :=
    (((q.1.1,v.1.1),(q.1.2,v.1.2.1),v.1.2.2.1),v.1.2.2.2)
  (((s,v.2.1),v.2.2.1,v.2.2.2.1,v.2.2.2.2,q.2),w.1,(w.2.1,z.2),z.1.2.2)

def choicer (W E : Type) (flag : Bool) : Formula Bit
    (fun z : Acquired W E => configure flag z.1.1.2) :=
  .focus (.snd (.fst (.fst .arg))) (configureCode flag)

def alphabet (W E : Type) : Linear (fun _ : Parcel W E => 0)
    (fun z => z.2.1.2.1.size)
    (fun z => Index.index (scale z.2.1.1) z.2.1.2.1) :=
  Index.bookCode _ (.fst (.fst (.fst (.snd .arg)))) (.fst (.snd (.fst (.snd .arg))))

def enrich (W : Type) (flag : Bool) (reader : E₀ → Digit) (z : Acquired W E₀) :
    Run (Census.Archive W E₀ × Edition) :=
  Cost.bind ((choicer W E₀ flag).run z) fun e =>
  Cost.bind (Cost.frame (issue reader) (separate (z,e))) fun y =>
    ((unite (y,((alphabet W E₀).run y).1)),((alphabet W E₀).run y).2)

theorem enrichChecked (W : Type) (flag : Bool) (fetch : Tour.RankReader Bit reader) :
    Checked Bit (enrich W flag reader) := by
  have a : Move Bit (separate (W := W) (E₀ := E₀)) := by unfold separate;certify_cost
  have b : Move Bit (unite (W := W) (E₀ := E₀)) := by unfold unite;certify_cost
  exact .bind (choicer W E₀ flag).check
    (.pipe (.input a (.frame (issueChecked fetch)))
      (.output (alphabet W E₀).checked b))

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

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

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Dial} {M : Scan} {z₁ z₂ : Plugs.Units}


abbrev SampleTariff := ℕ × ℕ × ℕ × ℕ

def budget (u : SampleTariff) (c₀ : ℕ) (p : Dial) (m : ℕ) :=
  tariff u.1 u.2.1 u.2.2.1 c₀ p m + u.2.2.2 * (m+1)

theorem alphabet_time (W E : Type) :
    ∃ b, ∀ z : Parcel W E, ((alphabet W E).run z).2 ≤ b * (z.2.1.2.1.size+1) := by
  obtain ⟨_,⟨C,e,h⟩,cost⟩ := (alphabet W E).time
  refine ⟨C,fun z => (cost z).trans ?_⟩
  apply Nat.mul_le_mul_right
  simpa using h z

def edition (π : Dial) (F : Offering.Roll) (M : Scan) : Edition :=
  (π,(F,Index.index (scale π) F),M)

theorem boundTime {v t m c u A b : ℕ}
    (init : v ≤ A) (stamp : t ≤ c) (book : u ≤ b*(m+1)) :
    v + (t + u + 1) + 1 ≤ c + (A+b+2)*(m+1) := by
  rw [Nat.add_mul,Nat.add_mul]
  have : A ≤ A*(m+1) := by rw [Nat.mul_succ];omega
  omega

attribute [local irreducible] issue alphabet choicer

theorem attached (reader : E₀ → Digit)
    (z : Census.Archive W E₀) (F : Offering.Roll) (p : Dial) (M : Scan) (flag : Bool)
    (choice : ((choicer W E₀ flag).run (z,F)).1 = p)
    (back : let d := (separate ((z,F),p)).2; (issue reader d).1 = (d,M))
    {c A b : ℕ} (init : ((choicer W E₀ flag).run (z,F)).2 ≤ A)
    (stamp : (issue reader (separate ((z,F),p)).2).2 ≤ c)
    (book : ∀ y : Parcel W E₀, ((alphabet W E₀).run y).2 ≤ b * (y.2.1.2.1.size+1)) :
    (enrich W flag reader (z,F)).1 = (z,edition p F M) ∧
    (enrich W flag reader (z,F)).2 ≤ c + (A+b+2)*(F.size+1) := by
  simp only [enrich,Cost.bind,Cost.frame,choice,back,(alphabet W E₀).value]
  exact ⟨rfl,boundTime init stamp (book _)⟩

def Enriched (W : Type) (flag : Bool) (reader : E₀ → Digit) (u : SampleTariff) :=
  ∀ {n m k} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {B : h.Bag} {F : Offering.Roll} {rot σ : ℕ → ℕ} {e₀ : E₀} {c₀ : ℕ} {D : Navigation.Atlas}
      {P : Tour.Points} {L : Library},
      Base h L P → Built h D → Printed B F.toList →
      Tour.Realizes G B.activeAt rot σ → Tour.ReadsRank (Tour.room n m) c₀ (reader e₀) σ →
      ∀ (w : W) (q : Delta.Room W) (tape : Axis.Tape),
      let z : Census.Archive W E₀ := ((h.stems L a.rows P w,D),q,tape,B.days,e₀)
      ∃ y, (enrich W flag reader (z,F)).1 = (z,y) ∧ Authorized flag B σ y ∧
        (enrich W flag reader (z,F)).2 ≤ budget u c₀ (setting flag n m) F.size

theorem ready (W : Type) (flag : Bool) (reader : E₀ → Digit) :
    ∃ u, Enriched W flag reader u := by
  obtain ⟨c,C,e,iss⟩ := issue_spec reader
  obtain ⟨A,early⟩ := (choicer W E₀ flag).bounded
  obtain ⟨b,book⟩ := alphabet_time W E₀
  refine ⟨(c,C,e,A+b+2),?_⟩
  intro n m k G s t a h B F rot σ e₀ c₀ D P L base kit ok day read w q tape
  let z : Census.Archive W E₀ := ((h.stems L a.rows P w,D),q,tape,B.days,e₀)
  obtain ⟨M,back,sound,fee⟩ := iss ok day read (set_legal base.size flag) (set_scale flag n m)
  have choice := ((choicer W E₀ flag).value (z,F)).trans (set_eq kit flag)
  have done := attached reader z F _ M flag choice back (early _) fee book
  exact ⟨_,done.1,⟨rfl,rfl,sound⟩,done.2⟩

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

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

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Dial} {M : Scan} {z₁ z₂ : Plugs.Units}


open GMP.Near.Micro

def batchRate (u : SampleTariff) (p r n : ℕ) :=
  let q := (2*u.1 + 2*Thick.price p r n + 6 + 7)
  let h := Thick.price (u.2.1*121^u.2.2.1) u.2.2.1 n
  6 + q*4 + h*21 + u.2.2.2*5

theorem rate_poly (u : SampleTariff) (p r : ℕ) :
    Poly Time.width (batchRate u p r) := by
  have t : Poly Time.width (Thick.price p r) := ⟨p,r,fun _ => le_rfl⟩
  have h : Poly Time.width (Thick.price (u.2.1*121^u.2.2.1) u.2.2.1) :=
    ⟨_,_,fun _ => le_rfl⟩
  have q := (((Poly.const Time.width (2*u.1)).add
    ((Poly.const Time.width 2).mul t)).plus 6).plus 7
  exact (((Poly.const _ 6).add (q.mul (.const _ 4))).add (h.mul (.const _ 21))).plus _

theorem bound_day {m k R j : ℕ} (pay : m ≤ 4*k) (pos : 0 < R)
    (lev : j ≤ 2*R) (A B C D : ℕ) (ht : B ≤ D) :
    5 + m*A + B*((2*j+1)*m+1) + 1 + C*(m+1) ≤
      (6 + A*4 + D*21 + C*5)*R*(k+1) := by
  have h : k+1 ≤ R*(k+1) := Nat.le_mul_of_pos_left _ pos
  have q : (2*j+1)*m + 1 ≤ 21*(R*(k+1)) := by
    have le := Nat.mul_le_mul (show 2*j+1 ≤ 5*R by omega) pay
    rw [show 5*R*(4*k) = 20*(R*k) by ring] at le
    rw [Nat.mul_succ R k]
    omega
  have l := Nat.mul_le_mul_left A (show m ≤ 4*(R*(k+1)) by omega)
  have r := Nat.mul_le_mul ht q
  have t := Nat.mul_le_mul_left C (show m+1 ≤ 5*(R*(k+1)) by omega)
  rw [Nat.mul_comm m A]
  conv_rhs => rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.mul_assoc A,Nat.mul_assoc D,Nat.mul_assoc C]
  omega

theorem budget_day (u : SampleTariff) (p r : ℕ) (flag : Bool)
    (ok : Printed B F.toList) :
    budget u (Thick.price p r n) (setting flag n m) F.size ≤
      batchRate u p r n * loadFactor flag n * (B.days*(k+1)+1) := by
  have m₀ : F.size ≤ 4*(B.days*(k+1)) := by simpa using ok.length
  refine bound_day m₀ (load_positive flag _) (set_level flag n m)
    _ _ _ (Thick.price (u.2.1*121^u.2.2.1) u.2.2.1 n) ?_
  unfold Thick.price
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by have := set_height flag n m;omega) _)

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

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

open GMP.Panels.Thick.Census
variable {F : Offering.Roll} {N : ℕ} {κ : Entry → ℕ} {v : Entry}
   {busy : 0 < B.count (.inl J)} {u₁ : ℕ}

open GMP.Panels.Thick.Navigation
variable {α β : Ticket} {ρ σ : ℕ → ℕ} {δ : Bool} {C₀ : Couple} {a₀ : Stamp}
variable {π : Dial} {M : Scan} {z₁ z₂ : Plugs.Units}


open GMP.Near.Micro

def prepare (flag : Bool) (ask : Shelf.Get W) {reader : E₀ → Digit}
    (fetch : Tour.RankReader Bit reader) :
    Routine Bit (Census.Archive W E₀) (Census.Archive W E₀ × Edition) :=
  ⟨fun z => Cost.bind (Census.rolling ask z) (enrich W flag reader),
    (Census.checkedRolling ask E₀).pipe (enrichChecked W flag fetch)⟩

def Prepares (flag : Bool) (ask : Shelf.Get W) (c : ℕ) {reader : E₀ → Digit}
    (fetch : Tour.RankReader Bit reader) (p r : ℕ) (fee : ℕ → ℕ) :=
  ∀ {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {L : Library} {P : Tour.Points} {B : h.Bag} {T : h.Itinerary} {ℓ : Tracks.Ledger G}
      {D : Navigation.Atlas} {A : Axis.Tape} {q : Delta.Room W} {rot rank : ℕ → ℕ}
      {e : E₀},
    Base h L P → Navigation.Built h D → T.Travels true B ℓ → T.Recorded B.days A →
    Delta.State B true ask c q → Tour.Realizes G B.activeAt rot rank →
    Tour.ReadsRank (Tour.room n m) (Thick.price p r n) (reader e) rank → ∀ w : W,
    let z : Census.Archive W E₀ := ((h.stems L a.rows P w,D),q,A,B.days,e)
    let v := (prepare flag ask fetch).run z
    ∃ y, v.1 = (z,y) ∧ Authorized flag B rank y ∧
      v.2 ≤ fee n * loadFactor flag n * (B.days*(k+1)+1)

theorem combined {a b A B m r : ℕ} (l : a ≤ A*(m+1))
    (g : b ≤ B*r*(m+1)) (pos : 0 < r) :
    a+b+1 ≤ (A+B+1)*r*(m+1) := by
  have x := l.trans (Nat.mul_le_mul_right (m+1) (Nat.le_mul_of_pos_right A pos))
  have y : 1 ≤ r*(m+1) := Nat.mul_pos pos (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

attribute [local irreducible] Census.rolling enrich

theorem preprocess (flag : Bool) (ask : Shelf.Get W) (c : ℕ) {reader : E₀ → Digit}
    (fetch : Tour.RankReader Bit reader) (p r : ℕ) :
    ∃ fee, Poly Time.width fee ∧ Prepares flag ask c fetch p r fee := by
  obtain ⟨f,poly,initial⟩ := Census.prints ask c E₀
  obtain ⟨u,finish⟩ := ready W flag reader
  refine ⟨_,(poly.add (rate_poly u p r)).plus 1,?_⟩
  intro n m k G s t a h L P B T ℓ D A q rot rank e₀ base kit hist rec state day ports w
  let z : Census.Archive W E₀ := ((h.stems L a.rows P w,D),q,A,B.days,e₀)
  let F := (Census.rolling ask z).1.2
  obtain ⟨back,ok,cost⟩ := initial base kit hist rec state w e₀
  have eq : (Census.rolling ask z).1 = (z,F) := Prod.ext back rfl
  obtain ⟨y,out,auth,fee⟩ := finish base kit ok day ports w q A
  change ∃ y, ((prepare flag ask fetch).run z).1 = (z,y) ∧ Authorized flag B rank y ∧
    ((prepare flag ask fetch).run z).2 ≤ _
  simp only [prepare,Cost.bind,eq]
  exact ⟨y,out,auth,combined cost (fee.trans (budget_day _ _ _ _ ok))
    (load_positive _ _)⟩

end GMP.Panels.Thick.Measure
