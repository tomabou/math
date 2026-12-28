import GMP.Panels.Thick.Measured

/-!
# Current-day measurements

One pair of physical endpoint reads per raw position supplies its
current stamp. Only the rank reader and temporary arrays are borrowed,
and the completed measures are returned separately.
-/

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


open GMP.Structures.Generation

abbrev Env (E : Type) := (ℕ × Array Tree.Row) × E
abbrev ReadyMark := ℕ × Bit × Rays.Stamp
def instructions (z : (ℕ × Array Tree.Row) × Offering.Entry) : ReadyMark × Ask Ticket :=
  ((Index.owner z.2,z.2.2.1,stampAt z.1.2 z.2.1),z.1.1,New z.1.2 z.2.1)

def instruct : Formula Bit instructions := by
  unfold instructions Index.owner New stampAt convert;fixed_formula

def tagged {E : Type} (reader : E → Digit) : WithState (Env E) Offering.Entry Sample :=
  fun z =>
  Cost.bind (instruct.run (z.1.1,z.2)) fun y =>
    let v := Rays.stamp (reader z.1.2) y.2
    ((z.1,y.1.1,y.1.2.1,y.1.2.2,v.1),v.2)

theorem checkedTag {E : Type} {reader : E → Digit} (fetch : Tour.RankReader Bit reader) :
    Checked Bit (tagged reader) := by
  have take : Move Bit (fun z : (Env E × Offering.Entry) × ReadyMark × Ask Ticket =>
      ((z.1.1.1,z.2.1),z.1.1.2,z.2.2)) := by certify_cost
  have post : Move Bit (fun z : ((ℕ × Array Tree.Row) × ReadyMark) × E × Rays.Stamp =>
      ((z.1.1,z.2.1),z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2.2)) := by certify_cost
  have ready := Rays.stamp_checked fetch
  unfold Rays.Reads at ready
  exact .bind (.input (.pair (.fst (.fst .arg)) (.snd .arg)) instruct.check)
    (.output (.input take (.frame ready)) post)

def sampled {E : Type} (reader : E → Digit) :=
  via (GMP.Structures.Generation.read (Offering.blank 0)) (tagged reader)

def pulled {E : Type} (reader : E → Digit) (z : Offering.Roll × Env E) :=
  Cost.bind (Cost.size z.1) fun n =>
    fill (sampled reader) (0,0,(false,0,0),false,0,0) (n,z)

theorem checkedPulled {E : Type} {reader : E → Digit} (fetch : Tour.RankReader Bit reader) :
    Checked Bit (pulled reader) := by
  have q : Checked Bit (sampled reader) :=
    via_checked (read_expr Offering.scalarEntry _) (checkedTag fetch)
  have pre : Expr Bit (fun z : Offering.Roll × Env E => Cost.size z.1) := by certify_cost
  exact .bind pre (.input .swap (fill_checked (by certify_cost) q (0,0,(false,0,0),false,0,0)))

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




def Preset (c : ℕ) := ∀ z, (instruct.run z).2 ≤ c ∧
  (Rays.arcCode.run (instructions z).2).2 ≤ c

theorem preset : ∃ c, Preset c := by
  obtain ⟨c,t⟩ := instruct.bounded
  obtain ⟨d,s⟩ := Rays.arcCode.bounded
  exact ⟨c+d,fun z => ⟨(t _).trans (Nat.le_add_right _ _),(s _).trans (Nat.le_add_left _ _)⟩⟩

def launch (n : ℕ) (R : Array Tree.Row) (F : Offering.Roll) (e : E₀) := (F,(n,R),e)

theorem indiv_bound {c : ℕ} (courier : Preset c) (ok : Printed B F.toList)
    (ports : Tour.ReadsRank (Tour.room n m) c₀ (reader e₀) σ) :
    GMP.Structures.Generation.Calls (sampled reader) (launch n a.rows F e₀) F.size
      (fun i => witness n a.rows σ (Index.rowAt F i)) (2*c + 2*c₀ + 6) := by
  intro i hi
  let v := Index.rowAt F i
  have hx : Rays.Allowed n m (New a.rows v.1) := by
    obtain ⟨x,m,eq⟩ := (ok.legal _ (Index.atIndex hi)).2
    unfold v; rw [eq]
    exact B.ticket_bound (new_label m)
  obtain ⟨q,d⟩ := Rays.stamp_spec ports hx
  have ⟨b,e⟩ := courier ((n,a.rows),v)
  change (Rays.arcCode.run (n,New a.rows v.1)).2 ≤ c at e
  change
    (sampled reader ((F,(n,a.rows),e₀),i)).1 = ((F,(n,a.rows),e₀),witness n a.rows σ v) ∧
      (sampled reader ((F,(n,a.rows),e₀),i)).2 ≤ 2*c+2*c₀+6
  simp only [sampled,GMP.Structures.Generation.via,GMP.Structures.Generation.read,Cost.read,Cost.bind,Cost.frame,
    tagged,instruct.value]
  change ((F,(n,a.rows),e₀),Index.owner v,v.2.1,stampAt a.rows v.1,
    (Rays.stamp (reader e₀) (n,New a.rows v.1)).1) = _ ∧
      1 + ((instruct.run ((n,a.rows),v)).2 +
        (Rays.stamp (reader e₀) (n,New a.rows v.1)).2 + 1) + 1 ≤ _
  rw [q]
  exact ⟨rfl,by omega⟩

theorem outcome {C : Array Sample}
    (reads : GMP.Structures.Generation.Reads C F.size (fun i => witness n a.rows σ (Index.rowAt F i))) :
    C = F.map (witness n a.rows σ) := by
  apply Array.ext_getElem?
  intro i
  by_cases lt : i < F.size
  · have atPoint : Index.rowAt F i = F[i] := by
      rw [Index.rowAt,Array.getElem?_eq_getElem lt,Option.getD_some]
    rw [reads.2 _ lt,Array.getElem?_map,Array.getElem?_eq_getElem lt]
    simp only [atPoint,Option.map_some]
  rw [Array.getElem?_eq_none (by rw [reads.1];omega),Array.getElem?_eq_none
    (by rw [Array.size_map];omega)]

theorem pull_spec {c : ℕ} (courier : Preset c) (ok : Printed B F.toList)
    (ports : Tour.ReadsRank (Tour.room n m) c₀ (reader e₀) σ) :
    let x := launch n a.rows F e₀
    (pulled reader x).1 = (x,F.map (witness n a.rows σ)) ∧
      (pulled reader x).2 ≤ 5 + F.size*(2*c+2*c₀+6+7) := by
  have call := indiv_bound courier ok ports
  obtain ⟨back,ok,t⟩ := call.spec (0,0,(false,0,0),false,0,0)
  have eq := outcome ok
  simp only [pulled,Cost.bind,Cost.size,show (launch n a.rows F e₀).1 = F from rfl]
  exact ⟨Prod.ext back eq,by omega⟩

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


abbrev Delivery (E : Type) := Dial × Offering.Roll × Env E

def issue (reader : E₀ → Digit) (z : Delivery E₀) :=
  Cost.bind (Cost.frame (pulled reader) z) fun y =>
    GMP.Reduction.ArrayCode.keep (y.1,y.2.1) (parcelCode.run (y.1,y.2.2))

theorem issueChecked (fetch : Tour.RankReader Bit reader) : Checked Bit (issue reader) := by
  let v := fun y : Dial × (Offering.Roll × Env E₀) × Array Sample =>
    ((y.1,y.2.1),y.1,y.2.2)
  have get : Move Bit v := by
    have tag : Scalar Bit Dial := by certify_cost
    have pre := Move.save (p := fun y : Dial × (Offering.Roll × Env E₀) × Array Sample => y.1)
      tag (.fst .arg)
    unfold v
    refine .comp pre (q := fun z => ((z.1.1,z.1.2.1),z.2,z.1.2.2)) ?_
    certify_cost
  exact .pipe (.frame (checkedPulled fetch))
    (.input get (.frame (parcelCode.checked.output .snd)))

def tariff (c C e P : ℕ) (p : Dial) (m : ℕ) :=
  5 + m*(2*c+2*P+6+7) + C*(slices p+depthD p+1)^e * ((2*level p+1)*m+1) + 1

theorem issue_spec (reader : E₀ → Digit) :
    ∃ c C e, ∀ {n m k} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
      {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive} {h : FrozenChart G s t k a}
      {B : h.Bag} {F : Offering.Roll} {rot σ : ℕ → ℕ} {e₀ : E₀} {c₀ : ℕ} {π : Dial},
      Printed B F.toList → Tour.Realizes G B.activeAt rot σ →
      Tour.ReadsRank (Tour.room n m) c₀ (reader e₀) σ →
      Legal π → scale π = span n m →
      let z := (π,launch n a.rows F e₀)
      ∃ M, (issue reader z).1 = (z,M) ∧ Ready B σ F π M ∧
        (issue reader z).2 ≤ tariff c C e c₀ π F.size := by
  obtain ⟨c,pr⟩ := preset
  obtain ⟨C,e,time⟩ := parcel_fee
  refine ⟨c,C,e,?_⟩
  intro n m k G s t a h B F rot σ e₀ c₀ p ok day ports laws size
  obtain ⟨eq,t⟩ := pull_spec pr ok ports
  let q := (p,F.map (witness n a.rows σ))
  have ready : Ready B σ F p (parcel p q.2.toList) := by
    refine ⟨ok,laws,size,⟨rot,day⟩,?_⟩
    simp only [q,Array.toList_map,collect]
  refine ⟨_,?_,ready,?_⟩
  · simp only [issue,Cost.frame,Cost.bind,eq,GMP.Reduction.ArrayCode.keep,parcelCode.value,q]
  simp only [issue,Cost.frame,Cost.bind,eq,GMP.Reduction.ArrayCode.keep,tariff]
  have qtime := time q
  simp only [q,Measure.width,Array.size_map] at qtime
  exact Nat.add_le_add_right (Nat.add_le_add t qtime) 1

end GMP.Panels.Thick.Measure
