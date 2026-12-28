import GMP.Panels.Thick.Measure
import GMP.Contact.Physical

/-!
# Numerical meaning of the two prefix structures

The old coordinate system uses cut intervals of the frozen tree chart.
This keeps an archive independent of the order of any initial Euler tour.
The current coordinates come from the rank reader on the day of issue.
The block of the cofactor is paired once in each measure, with a second
contact against the current tree in the mixed product.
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


/-- The change log lists the raw exchange set exactly once. -/
theorem points (ok : Printed B F.toList) :
    (F.toList.map Prod.fst).toFinset = B.U.image Names.num := by
  ext i
  rw [List.mem_toFinset,List.mem_map,mem_image]
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨x,hx,eq⟩ := (ok.legal _ hv).2
    exact ⟨x,hx,eq.symm.trans e⟩
  rintro ⟨x,hx,rfl⟩
  exact ok.cover _ hx

theorem counted (ok : Printed B F.toList) (f : Offering.Entry → Bit)
    (g : Node n m → Bit)
    (agree : ∀ v ∈ F.toList, ∀ x ∈ B.U, v.1 = num x → f v = g x) :
    (F.toList.map f).sum = ∑ x ∈ B.U, g x := by
  trans ((F.toList.map Prod.fst).map (fun q => g (Names.decode n m q))).sum
  · rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    obtain ⟨x,hx,eq⟩ := (ok.legal _ hv).2
    rw [agree v hv x hx eq,Function.comp_apply,eq,Names.decode_num]
  rw [← List.sum_toFinset _ ok.fresh,points ok,sum_image Names.injective.injOn]
  simp only [Names.decode_num]

theorem shell_found (ok : Printed B F.toList) (hv : v ∈ F.toList)
    (busy : 0 < B.count (.inl J)) (eq : v.1 = num x) :
    (Index.owner v = h.topID J ↔ x ∈ h.cluster J.val B.proposal) ∧
      (Index.owner v = h.topID J → v.2.1 = h.beta J.val B.proposal x) := by
  have known (e : Index.owner v = h.topID J) :
      x ∈ h.cluster J.val B.proposal ∧ v.2.1 = h.beta J.val B.proposal x := by
    obtain ⟨_,t⟩ := Index.classed ok hv e
    obtain ⟨y,m,b,l⟩ := t.point
    obtain rfl := Names.injective (b.symm.trans eq)
    exact ⟨m,l⟩
  refine ⟨⟨fun e => (known e).1,?_⟩,fun e => (known e).2⟩
  intro mem
  obtain ⟨z,hz,b,t⟩ := ok.issued _ busy _ mem
  have same := List.inj_on_of_nodup_map ok.fresh hv hz (eq.trans b.symm)
  exact same ▸ t.label

theorem owner_lt (ok : Printed B F.toList) (hv : v ∈ F.toList) :
    2*Index.owner v+1 < span n m := by
  have := span_chart n m
  rcases (ok.legal _ hv).1 with blank | ⟨J,_,t⟩
  · have eq : Index.owner v = 0 := congrArg Index.owner blank
    rw [eq]; omega
  have := h.top_inside J
  rw [show Index.owner v = _ from t.label]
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


/-- The static chart is independent of which initial tour was supplied.
The endpoint shift realizes weak lower bounds by strict comparisons. -/
def convert (r : Tree.Row) : Stamp :=
  if r.1 then (true,r.2) else (false,r.2.1+1,r.2.2+1)

def stampAt (R : Array Tree.Row) (i : ℕ) := convert (Tree.row R i)

def Ordinary (n : ℕ) (r : Tree.Row) :=
  if r.1 then Tree.interval r.2 n else r.2.1 ≤ n ∧ r.2.2 ≤ n

theorem blank_ok (n : ℕ) : Ordinary n Tree.blank := by simp [Ordinary,Tree.blank]

theorem ordinary (y : h.Primary i) : Ordinary n (Tree.row a.rows i) := by
  rcases y with rfl | ⟨x,rfl,_⟩
  · rw [h.chart.null]; exact blank_ok _
  rcases x with ⟨u,b⟩|v|⟨j,b⟩
  · by_cases m : (u,b) ∈ Instance.positions s
    · rw [num,h.chart.selected _ m]
      exact h.chart.cut_bound _ m
    rw [num,h.chart.other _ m]
    exact ⟨(Fin.isLt _).le,(Fin.isLt _).le⟩
  · by_cases fixed : h.chart.c v = v
    · rw [num,h.chart.root _ fixed]
      exact h.chart.root_bound _ fixed
    rw [num,h.chart.inactive _ fixed]; exact blank_ok _
  rw [num,Intervals.unused h.chart]
  exact blank_ok _

theorem flat (y : h.Primary i) : Small (span n m) (stampAt a.rows i) := by
  have ok := ordinary y
  have z : n+1 < span n m := by
    have := span_room n m
    rw [Tour.room_eq] at this
    omega
  unfold Ordinary Tree.interval at ok
  unfold stampAt convert Small
  split at ok <;> simp only [*,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem indicator {I : ℕ × ℕ} (srt : I.1 ≤ I.2) (q : ℕ) :
    Tour.cmp false I.1 (q+1) + Tour.cmp false I.2 (q+1) = Intervals.indicator I q := by
  unfold Tour.cmp Intervals.indicator
  simp only [Bool.false_eq_true,ite_false]
  split_ifs <;> first | decide | exfalso; omega

theorem pair_conversion {R S : Tree.Row} (u : Ordinary n R) (v : Ordinary n S) :
    Rays.contact (convert R,convert S) = Intervals.symmetric R S := by
  unfold Ordinary at u v
  cases e : R.1 <;> cases f : S.1 <;>
    simp only [Rays.contact,convert,e,f,Intervals.symmetric,Intervals.entry,ite_true,
      Bool.false_eq_true,ite_false,zero_add,add_zero] at u v ⊢
  · rw [Rays.crossing,indicator v.1.le,indicator v.1.le,Intervals.test,sub_eq_add_neg,CharTwo.neg_eq]
  rw [Rays.crossing,indicator u.1.le,indicator u.1.le,Intervals.test,sub_eq_add_neg,CharTwo.neg_eq]

theorem contact (u : h.Primary i) (v : h.Primary j) :
    Rays.contact (stampAt a.rows i,stampAt a.rows j) = unitOf i ⬝ᵥ h.K0 *ᵥ unitOf j := by
  rw [← h.primary_contact h.chart u v,Probe.probe_val]
  exact pair_conversion (ordinary u) (ordinary v)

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


def witness (n : ℕ) (R : Array Tree.Row) (σ : ℕ → ℕ) (v : Offering.Entry) : Sample :=
  (Index.owner v,v.2.1,stampAt R v.1,imprint σ n (New R v.1))

def collect (p : Dial) (n : ℕ) (R : Array Tree.Row) (σ : ℕ → ℕ) (A : Offering.Roll) :=
  parcel p (A.toList.map (witness n R σ))

theorem witness_good (ok : Printed B F.toList)
    (day : Tour.Realizes G B.activeAt rank σ) (hv : v ∈ F.toList) :
    Good (span n m) (witness n a.rows σ v) := by
  obtain ⟨x,hx,eq⟩ := (ok.legal _ hv).2
  have l := flat (h := h) (i := num x) (.inr ⟨x,rfl,B.U_major hx⟩)
  have r := marks day (B.ticket_bound (new_label hx))
  rw [← eq] at l r
  refine ⟨owner_lt ok hv,l,r,?_⟩
  cases e : (Tree.row a.rows v.1).1 <;> simp [witness,imprint,New,stampAt,convert,e]

theorem mark_old (y : h.Primary i) (z : h.major x) :
    Rays.contact (stampAt a.rows i,stampAt a.rows (num x)) =
      (unitOf i ᵥ* h.K0) x := by
  rw [Measure.contact y (.inr ⟨x,rfl,z⟩),Matrix.dotProduct_mulVec]
  rw [show unitOf (num x) = atom x from funext (unitOf_name x),dotProduct_comm,test_atom]

theorem mark_new (day : Tour.Realizes G B.activeAt rank σ)
    (lbl : B.Labels α) (hx : x ∈ B.U) :
    Rays.contact (imprint σ n α,imprint σ n (New a.rows (num x))) =
      (unitOf α.2 ᵥ* B.current) x := by
  rw [B.impressed day lbl (new_label hx),Matrix.dotProduct_mulVec]
  change _ ⬝ᵥ unitOf (num x) = _
  rw [show unitOf (num x) = atom x from funext (unitOf_name x),dotProduct_comm,test_atom]

theorem key_bound (J : h.Peak) : 2*h.topID J+1 < span n m := by
  have := h.top_inside J
  have := span_chart n m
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


noncomputable def against (B : h.Bag) (J : h.Peak) (C : SignalSpace n m) : SignalSpace n m :=
  fun x => if x ∈ h.cluster J.val B.proposal then (C ᵥ* h.K0) x else 0

theorem against_offset (B : h.Bag) (J : h.Peak) (x : Node n m) (pos : 0 < j) (b : Bool) :
    against B J (h.stencil (h.exitAt J j x b)) = B.offset (h.exitAt J j x b) :=
  funext fun _ => (B.offset_at J x j pos b _).symm

theorem against_add (B : h.Bag) (J : h.Peak) (C E : SignalSpace n m) :
    against B J (C+E) = against B J C + against B J E := by
  ext x
  simp only [against,Matrix.add_vecMul,Pi.add_apply]
  split <;> simp

structure Ready (B : h.Bag) (σ : ℕ → ℕ) (F : Offering.Roll)
    (π : Dial) (M : Scan) : Prop where
  printed : Printed B F.toList
  legal : Legal π
  scale_eq : scale π = span n m
  day : ∃ rot, Tour.Realizes G B.activeAt rot σ
  scanned : M = collect π n a.rows σ F

theorem Ready.pays (valid : Ready B σ F π M) :
    ∀ u ∈ F.toList.map (witness n a.rows σ), Good (scale π) u := by
  obtain ⟨rot,d⟩ := valid.day
  rw [valid.scale_eq]
  intro u mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact witness_good valid.printed d hv

theorem single_bit (ok : Printed B F.toList) (σ : ℕ → ℕ) (h₀ : h.Primary i)
    (busy : 0 < B.count (.inl J)) (hv : v ∈ F.toList) (hx : x ∈ B.U) (eq : v.1 = num x) :
    one (h.topID J) (stampAt a.rows i) (witness n a.rows σ v) =
      (unitOf i ᵥ* h.K0) x * h.beta J.val B.proposal x := by
  obtain ⟨iff,bit⟩ := shell_found ok hv busy eq
  simp only [one,witness,eq,mark_old h₀ (B.U_major hx)]
  split
  next e => rw [bit e]
  next e =>
    have z : h.beta J.val B.proposal x = 0 := by
      by_contra nz
      exact e (iff.mpr (h.beta_within (h.peak _).1 _ _ nz))
    rw [z,mul_zero]

theorem mixed_bit (ok : Printed B F.toList) (day : Tour.Realizes G B.activeAt rank σ)
    (h₀ : h.Primary i) (h₁ : B.Labels α)
    (busy : 0 < B.count (.inl J)) (hv : v ∈ F.toList) (hx : x ∈ B.U) (eq : v.1 = num x) :
    two (h.topID J) (stampAt a.rows i) (imprint σ n α) (witness n a.rows σ v) =
      (unitOf α.2 ᵥ* B.current) x * against B J (unitOf i) x := by
  obtain ⟨iff,_⟩ := shell_found ok hv busy eq
  simp only [two,witness,eq,mark_old h₀ (B.U_major hx),mark_new day h₁ hx,iff,against]
  split <;> simp [mul_comm]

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


theorem Ready.cofactor (valid : Ready B σ F π M) (busy : 0 < B.count (.inl J))
    (h₀ : h.Primary i) : look π (h.topID J) (stampAt a.rows i) M.1 =
      unitOf i ⬝ᵥ h.K0 *ᵥ h.beta J.val B.proposal := by
  rw [valid.scanned,collect,look_value valid.legal valid.pays
    (by rw [valid.scale_eq]; exact key_bound J)
    (by rw [valid.scale_eq]; exact flat h₀),List.map_map,Matrix.dotProduct_mulVec]
  unfold dotProduct
  trans ∑ x ∈ B.U, (unitOf i ᵥ* h.K0) x * h.beta J.val B.proposal x
  · exact counted valid.printed _ _
      (fun _ hv _ hx eq => single_bit valid.printed σ h₀ busy hv hx eq)
  apply sum_subset (subset_univ _)
  intro x _ out
  have z : h.beta J.val B.proposal x = 0 := by
    by_contra nz
    exact out (B.local_sub J (h.beta_within (h.peak _).1 _ _ nz))
  rw [z,mul_zero]

theorem Ready.cross (valid : Ready B σ F π M) (busy : 0 < B.count (.inl J))
    (h₀ : h.Primary i) (h₁ : B.Labels α) :
    spot π (h.topID J) (stampAt a.rows i) (imprint σ n α) M.2 =
      unitOf α.2 ⬝ᵥ B.current *ᵥ against B J (unitOf i) := by
  obtain ⟨r,day⟩ := valid.day
  rw [valid.scanned,collect,spot_value valid.legal valid.pays
    (by rw [valid.scale_eq]; exact key_bound J)
    (by rw [valid.scale_eq]; exact flat h₀)
    (by rw [valid.scale_eq]; exact marks day (B.ticket_bound h₁)),
    List.map_map,Matrix.dotProduct_mulVec]
  unfold dotProduct
  trans ∑ x ∈ B.U, (unitOf α.2 ᵥ* B.current) x * against B J (unitOf i) x
  · exact counted valid.printed _ _
      (fun _ hv _ hx eq => mixed_bit valid.printed day h₀ h₁ busy hv hx eq)
  apply sum_subset (subset_univ _)
  intro x _ out
  rw [against,ite_eq_right (fun m : x ∈ h.cluster J.val B.proposal => out (B.local_sub J m)),mul_zero]

def single (p : Dial) (o : ℕ) (R : Array Tree.Row) (u : Plugs.Units) (s : Sparse) :=
  Rays.plus (look p o (stampAt R u.1) s,look p o (stampAt R u.2) s)
def across (p : Dial) (o : ℕ) (R : Array Tree.Row) (u : Plugs.Units) (v : Rays.Print)
    (s : Sparse) :=
  Rays.total ((spot p o (stampAt R u.1) v.1 s,spot p o (stampAt R u.1) v.2 s),
    spot p o (stampAt R u.2) v.1 s,spot p o (stampAt R u.2) v.2 s)

theorem Ready.single (valid : Ready B σ F π M) (busy : 0 < B.count (.inl J))
    (raw : h.Shows z₁ C) :
    Measure.single π (h.topID J) a.rows z₁ M.1 = C ⬝ᵥ h.K0 *ᵥ h.beta J.val B.proposal := by
  rw [Measure.single,Rays.plus,valid.cofactor busy raw.left,valid.cofactor busy raw.right,
    raw.value,readUnits,add_dotProduct]

theorem Ready.across (valid : Ready B σ F π M) (busy : 0 < B.count (.inl J))
    (raw : h.Shows z₁ C) (now : B.Carries C₀ E) :
    Measure.across π (h.topID J) a.rows z₁ (images σ n C₀) M.2 =
      E ⬝ᵥ B.current *ᵥ against B J C := by
  simp only [Measure.across,images,Rays.total,Rays.plus,valid.cross busy raw.left now.left,
    valid.cross busy raw.left now.right,valid.cross busy raw.right now.left,
    valid.cross busy raw.right now.right,raw.value,now.value,readUnits,against_add,
    Matrix.mulVec_add,add_dotProduct,dotProduct_add]

end GMP.Panels.Thick.Measure
