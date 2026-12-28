import GMP.Panels.Thick.Pinpoint
import GMP.Panels.Thick.Signed

/-!
# The high-radix device

Preparing a day charges one factor of the radix per listed position.
The coordinate procedure has a fixed number of scalar layers. This
contract returns both the semantic result for admitted probes and an
unrestricted ownership guarantee for all inputs.
-/

namespace GMP.Panels.Thick.Correct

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
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


structure Sent (B : h.Bag) (c : h.Terminal) (s : ℕ) (gate : Bool) (q : Four) : Prop where
  old : B.Carries q.1 (Refresh.mix B.U (h.stencil c) 0)
  fresh : ∃ o X, B.SparseVersion c o X ∧ B.Carries q.2 X ∧ Shape B c o gate
  full : gate = true → ∃ J, 0 < B.count (.inl J) ∧ s = h.topID J ∧
    against B J (h.stencil c) = B.offset c

theorem Sent.result {s : ℕ} {q : Four} (sent : Sent B c s γ q) : Thick.Result B c q := by
  obtain ⟨o,X,sv,cu,_⟩ := sent.fresh
  exact ⟨sent.old,_,_,sv,cu⟩

theorem decorate {s : ℕ} {test : ℕ → Bool} (lib : Trail.Valid h L)
    (req : Thick.Allowed B b e z₁) (has : ∀ x, test (num x) = true ↔ x ∈ B.U)
    (rep : Reply B (h.socket b e) s γ z₂) :
    Sent B (h.socket b e) s γ
      (FrozenChart.publish a.rows test (decide (h.rank e.row % 2 = 0)) z₁ z₂) := by
  obtain ⟨o,X,v,shown,shape⟩ := rep.short
  refine ⟨(publish_spec lib req has v shown).old,⟨o,_,v.paint lib.lineage,?_,shape⟩,rep.full⟩
  rw [← badge_flag req]
  exact B.as_pair (paint_marks shown v.ver) (fun _ nz => painted_side v.ver nz)

def boxAt (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points) (w : W)
    (D : Navigation.Atlas) (V : Edition) : Body W :=
  ((h.stems L a.rows P w,D),V)

def markFor (z : Prompt W) : Legend := label (pose z)
def branch (z : Prompt W) := (markFor z).1.1
def takesAll (z : Prompt W) := mainExit z.1.2 (markFor z)

theorem named (cert : Authorized flag B σ V) (x : Node n m) :
    Index.tally V.2.1.2.1 (num x) = true ↔ x ∈ B.U := by
  rw [cert.book]
  exact Index.named cert.ready.printed x

attribute [local irreducible] FrozenChart.publish label shortAt mainExit

theorem delivered (base : Base h L P) (kit : Built h D₀) (cert : Authorized flag B σ V)
    (req : Thick.Allowed B b e z₁) (w : W) :
    let z := (boxAt h L P w D₀ V,request b e z₁)
    Sent B (h.socket b e) (branch z) (takesAll z) (bulletin z) := by
  have v := (role base.lib req).answer base kit cert req.shows
  exact decorate base.lib req (named cert) v

theorem polarity (h : FrozenChart G s t k a) (L : Library) (P : Tour.Points)
    (D : Navigation.Atlas) (V : Edition) (b : Bool) (e : h.Badge) (u : Plugs.Units) (w : W) :
    let q := bulletin (boxAt h L P w D V,request b e u)
    let flag := decide (h.rank e.row % 2 = 0)
    Cords.Uniform q.1 flag ∧ Cords.Uniform q.2 flag := by
  exact publish_signed a.rows (Index.tally V.2.1.2.1) (decide (h.rank e.row % 2 = 0))
    u (shortAt L D a.rows V (label ((L,h.pack.1.1),b,e.row.val)) u)

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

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
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


def charge (c d : ℕ) (z : Prompt W) := c * (area z + 1)^d
def Uniform (W : Type) (c d : ℕ) :=
  ∀ z : Prompt W, (pinpoint.run z).2 ≤ charge c d z

theorem uniform (W : Type) : ∃ c d, Uniform W c d := by
  obtain ⟨c,d,t⟩ := (print (W := W)).time
  exact ⟨c,d,t⟩

def scaleTime (c d n : ℕ) := c * (Navigation.depth n + 1)^d
def nearTime (c d : ℕ) := c * (96 + 1)^d

theorem polyTime (c d : ℕ) : Poly Time.width (scaleTime c d) := by
  unfold scaleTime
  induction d with
  | zero =>
    simpa only [pow_zero,Nat.mul_one] using Poly.const Time.width c
  | succ d ih =>
    have dep : Poly Time.width Navigation.depth := Navigation.depth_small id
    simpa only [pow_succ,mul_assoc] using ih.mul (dep.plus 1)

theorem charge_today {c d : ℕ} (cert : Authorized flag B σ V) (w : W)
    (q : Thick.Query) :
    charge c d (boxAt h L P w D₀ V,q) = if flag then nearTime c d else scaleTime c d n := by
  change c * (slices V.1 + 1)^d = _
  rw [cert.configured]
  cases flag <;> rfl

theorem serve {c d : ℕ} (p : Uniform W c d) (base : Base h L P) (kit : Built h D₀)
    (cert : Authorized flag B σ V) (req : Thick.Allowed B b e z₁) (w : W) :
    let z := boxAt h L P w D₀ V
    let answer := pinpoint.run (z,request b e z₁)
    answer.1.1 = z ∧ Thick.Result B (h.socket b e) answer.1.2 ∧
      answer.2 ≤ if flag then nearTime c d else scaleTime c d n := by
  dsimp only
  rw [pinpoint_value]
  exact ⟨rfl,(delivered base kit cert req w).result,
    (p _).trans_eq (charge_today cert w _)⟩

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick.Correct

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
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}


abbrev EntryRoutine (W E : Type) :=
  Routine Bit ((Body W × E) × Axis.Face × Axis.Face) ((Body W × E) × Bit)

def coupled (flag : Bool) (ask : Shelf.Get W) {reader : E₀ → Digit}
    (fetch : Tour.RankReader Bit reader) (enter : EntryRoutine W E₀) (c d : ℕ) : Device W E₀ where
  D := Navigation.Atlas
  Y := Edition
  init := startAtlas W
  prepare := Measure.prepare flag ask fetch
  coordinates := pinpoint
  entry := enter
  Known := Navigation.Built
  Good := Authorized flag
  coefficient := c
  exponent := d

variable {fetch : Tour.RankReader Bit reader} {enter : EntryRoutine W E₀}
   {c₁ d₁ : ℕ} {fee : ℕ → ℕ}

theorem coupled_transparent : Transparent (coupled flag ask fetch enter c₀ d₀) :=
  fun _ => rfl

theorem coupled_signed : Signed (coupled flag ask fetch enter c₀ d₀) := by
  intro n m k G s t a h L P B d y rank b e u base kit auth req w
  let z := (boxAt h L P w d y,request b e u)
  let par := decide (h.rank e.row % 2 = 0)
  change Cords.Uniform (pinpoint.run z).1.2.1 par ∧ Cords.Uniform (pinpoint.run z).1.2.2 par
  rw [pinpoint_value]
  exact polarity h L P d y b e u w

theorem coupled_total (g : Uniform W c₁ d₁)
    (ok : ∀ n, (if flag then nearTime c₁ d₁ else scaleTime c₁ d₁ n) ≤ fee n) :
    Total (coupled flag ask fetch enter c₀ d₀) fee := by
  refine ⟨Measure.volume,Measure.press,?_⟩
  intro n m k G s t a h L P B d y rank base kit auth w q
  let z := boxAt h L P w d y
  change _ ∧ (pinpoint.run (z,q)).2 ≤ fee n
  exact ⟨rfl,(g _).trans ((charge_today auth w q).trans_le (ok n))⟩

end GMP.Panels.Thick.Correct

namespace GMP.Panels.Thick

open GMP.Panels.FrozenChart GMP.Panels.Thick.Correct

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
variable {π : Measure.Dial} {M : Measure.Scan} {z₁ z₂ : Plugs.Units}
open GMP.Panels.Thick.Measure GMP.Contact
variable {V : Edition} {flag : Bool} {D₀ : Navigation.Atlas} {d₁ : h.Draft} {γ : Bool}
variable {l : Legend} {o : Option h.Peak} {v₀ : Paper}
open GMP.Near.Micro
variable {T₁ T₂ : Type}
open GMP.Panels.Thick.Correct


/-- Near tables use a Schur recurrence in place of a direct paired
lookup. This branch of the shared interface is never used. -/
def noEntry (W E : Type) : EntryRoutine W E where
  run z := ret (z.1,0)
  checked := .value (.split .arg (.take .field (.lit .field 0)))

theorem near_device (ask : Shelf.Get W) (c : ℕ) {reader : E₀ → Digit}
    (fetch : Tour.RankReader Bit reader) (p r : ℕ) :
    ∃ F : Device W E₀, WorksNear F ask c reader p r ∧
      Total F (fun _ => F.coefficient) ∧ Signed F ∧ Transparent F := by
  obtain ⟨C,init⟩ := Navigation.start_price W
  obtain ⟨fee,⟨g,d,bd⟩,prep⟩ := Measure.preprocess true ask c fetch p r
  obtain ⟨A,j,access⟩ := Correct.uniform W
  let v := C + g + nearTime A j
  have v₁ : C ≤ v := by unfold v; omega
  have v₂ : g ≤ v := by unfold v; omega
  have v₃ : nearTime A j ≤ v := by unfold v; omega
  refine ⟨coupled true ask fetch (noEntry W E₀) v d,?_,
    coupled_total access (fun _ => v₃),coupled_signed,coupled_transparent⟩
  intro n m k G s t a h L P base w
  constructor
  · exact ⟨_,Navigation.atlas_value base w,Navigation.complete base.size,
      (init base w).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v₁))⟩
  · intro B T ℓ D A q e rot rank kit hist rec state day ports
    obtain ⟨V,out,auth,feeV⟩ := prep (e := e) base kit hist rec state day ports w
    have le : fee n ≤ Thick.price v d n := (bd n).trans (Nat.mul_le_mul_right _ v₂)
    exact ⟨V,out,auth,feeV.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ le))⟩
  · intro B D V rank b e u kit auth req
    obtain ⟨back,result,fee⟩ := serve access base kit auth req w
    exact ⟨back,result,fee.trans v₃⟩

end GMP.Panels.Thick
