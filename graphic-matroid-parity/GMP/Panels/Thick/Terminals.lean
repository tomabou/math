import GMP.Panels.Thick.Day
import GMP.Panels.Thick.Projection
import GMP.Panels.Thick.Transparent

/-!
# Corrected coordinates for an admitted terminal

A terminal word selects an unmodified probe, a successor entrance, a blank
exit or an ordinary exit. For the last case, the lateral query is a single
turning-witness lookup at the junction of the stored anchor and the exit.
The returned two-unit vector is certified before the parity projection.
The final separation test is asymmetric, since only the second argument may
need its full offset in an exact table entry.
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


abbrev Source := Library × Array Shell.Meta
abbrev Legend := Contact.Mark × ℕ × ℕ × ℕ

def label (z : Source × Bool × ℕ) : Legend :=
  let m := Contact.markAt (z.1.2,z.2.1,z.2.2)
  let v := Plugs.plan (z.1,true,z.2.2)
  (m,(readAt z.1.2 z.2.2).kind,v.2.1,v.2.2.2)

def labelCode : Formula Bit label := by
  unfold label
  fixed_formula [Contact.markCode,Plugs.planCode]

inductive Role (B : h.Bag) : h.Terminal → Legend → Prop
  | plain {c : h.Terminal} {l : Legend} (outside : l.1.1 = 0) (nil : B.offset c = 0) :
      Role B c l
  | pin {J : h.Peak} {j : ℕ} {l : Legend}
      (key : l.1 = (h.topID J,j,false)) (new : B.count (.inl J) < j)
      (permit : B.OpenProbe (h.inlet (.inl J) j)) :
      Role B (h.inlet (.inl J) j) l
  | silent {J : h.Peak} {j : ℕ} {l : Legend} (b : Bool)
      (key : l.1 = (h.topID J,j,true)) (muted : l.2.1 ≠ 3) (pos : 0 < j) :
      Role B (h.outlet (.inl J) j (h.encoding (.inl J) none b)) l
  | scan {J : h.Peak} {j : ℕ} {x : Node n m} (b : Bool)
      (sc : h.scanned J j x) (new : B.count (.inl J) < j) (permit : B.permits J x) :
      Role B (h.exitAt J j x b) ((h.topID J,j,true),3,num x,h.level x)

theorem label_at (h : FrozenChart G s t k a) (L : Library) (r : Row n m) (b : Bool) :
    let v := Plugs.plan ((L,h.pack.1.1),true,r.val)
    label ((L,h.pack.1.1),b,r.val) =
      (((h.word r).shell,(h.word r).step,leaves (h.word r) b r.val),
        (h.word r).kind,v.2.1,v.2.2.2) := rfl

theorem role_input (read : h.unpack r = some (.inr d₁)) (L : Library)
    (used : B.usable true d₁) (entrance : leaves (h.word r) b r.val = false) :
    Role B (h.inlet d₁.group d₁.step) (label ((L,h.pack.1.1),b,r.val)) := by
  obtain ⟨J|p,j,q,live,copy⟩ := d₁
  · have adm := B.at_input (g := .inl J) (j := j) (q := q) live used
    refine Role.pin ?_ used.1 adm.valid
    rw [label_at,entrance,h.word_of read,h.word_position]
    rfl
  apply Role.plain _ rfl
  rw [label_at,entrance,h.word_of read,h.word_position]
  rfl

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


theorem role_output (lib : Trail.Valid h L) (read : h.unpack r = some (.inr d₁))
    (used : B.usable true d₁) (out : leaves (h.word r) b r.val = true) (c : Bool) :
    Role B (h.outlet d₁.group d₁.step (h.encoding d₁.group d₁.key c))
      (label ((L,h.pack.1.1),b,r.val)) := by
  have valid := (B.at_output used c).valid
  obtain ⟨J|p,j,q,live,copy⟩ := d₁
  · rcases q with _|x
    · refine Role.silent c ?_ ?_ live.2.1
      · rw [label_at,out,h.word_of read,h.word_position]; rfl
      rw [label_at,h.word_of read,h.record_kind]
      exact (by decide : 4 ≠ 3)
    have slot := h.job_at lib live copy read
    rw [label_at,out,h.word_of read,h.word_position,h.record_kind,slot]
    exact Role.scan c copy used.1 ((B.exit_permitted copy c).mp valid)
  apply Role.plain _ rfl
  rw [label_at,out,h.word_of read,h.word_position]
  rfl

theorem role (lib : Trail.Valid h L) (req : Thick.Allowed B b e z₁) :
    Role B (h.socket b e) (label ((L,h.pack.1.1),b,e.row.val)) := by
  rcases read : h.unpack e.row with _|z|u
  · exact ((h.unpack_empty.mp read) (B.known req.live)).elim
  · have low : h.rank e.row = 0 := h.rank_of read
    have bt : b = true := Bool.eq_true_of_not_eq_false
      (fun eq => (req.shape eq).ne low.symm)
    subst b
    change Role B (h.lowerFace e.row e.actual) _
    rw [lowerFace,read]
    apply Role.plain _ rfl
    rw [label_at,h.word_of read]
    rfl
  rw [h.socket_at read b (e := e) rfl]
  have used := (B.at_draft read).mp req.live
  cases out : leaves (h.word e.row) b e.row.val
  · exact role_input read L used out
  exact role_output lib read used out e.actual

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


def applyUnit (v : ℕ × Bit) := if Measure.weight v.2 = 0 then 0 else v.1

theorem factUnit (mx : h.major x) (b : Bit) :
    h.Primary (applyUnit (num x,b)) ∧ unitOf (applyUnit (num x,b)) = b • atom x := by
  by_cases z : b = 0
  · subst b
    refine ⟨.inl rfl,?_⟩
    rw [zero_smul]
    exact funext unitOf_zero
  rw [Pf.nonzero _ z,one_smul]
  have e : applyUnit (num x,1) = num x := by simp [applyUnit,Measure.weight]
  rw [e]
  exact ⟨.inr ⟨x,rfl,mx⟩,funext (unitOf_name _)⟩

theorem pointShown (m : h.major x) : h.Shows (num x,0) (atom x) := by
  refine ⟨.inr ⟨x,rfl,m⟩,.inl rfl,?_⟩
  funext z
  simp [readUnits,unitOf_name]

def plates (R : Array Tree.Row) (u : Plugs.Units) : Rays.Print :=
  (stampAt R u.1,stampAt R u.2)

def raw (R : Array Tree.Row) (u v : Plugs.Units) :=
  Rays.inner (plates R u,plates R v)

theorem raw_eq (left : h.Shows z₁ C) (right : h.Shows z₂ E) :
    raw a.rows z₁ z₂ = C ⬝ᵥ h.K0 *ᵥ E := by
  simp only [raw,Rays.inner,Rays.total,Rays.plus,plates,
    Measure.contact left.left right.left,Measure.contact left.left right.right,
    Measure.contact left.right right.left,Measure.contact left.right right.right,
    left.value,right.value,readUnits,Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  ac_rfl

def Speaks (h : FrozenChart G s t k a) (v : Paper) : Focus n m → Prop
  | none => v.1.1 = 0
  | some (x,E) => v.1.1 ≠ 0 ∧ v.2.1 = num x ∧ h.Shows v.2.2 E

theorem focus_primary (factor : h.Factor j B.proposal d (some (x,E))) : h.major x := by
  cases factor with
  | single direct => exact B.U_major (mem_union_left _ (mem_filter.mp direct).1)
  | branch _ read => exact read.real

def select (R : Array Tree.Row) (F : Offering.Roll) (q : Sparse) (o y : ℕ)
    (z : Plugs.Units) (v : Paper) (w : Bit) : Plugs.Units :=
  let a := if v.1.1=0 then 0 else raw R z v.2.2
  let t := Index.coefficient F q o v.2.1
  (applyUnit (y,w + a*t), applyUnit (v.2.1,a))

theorem brief_shown {f : Focus n m} {v : Paper}
    (ok : Printed B F.toList) (busy : 0 < B.count (.inl J))
    (read : h.Readable J.val B.proposal y) (factor : h.Factor j B.proposal d f)
    (info : Speaks h v f) (shown : h.Shows z₁ C) :
    h.Shows (select a.rows F (Index.index (span n m) F).1 (h.topID J) (num y)
      z₁ v (C ⬝ᵥ h.K0 *ᵥ h.beta J.val B.proposal))
      (h.brief J.val B.proposal y f C) := by
  rcases f with _|⟨x,E⟩
  · change v.1.1 = 0 at info
    simp only [select,info,ite_true,zero_mul,add_zero,brief,extraAtom,zero_dotProduct]
    have z : applyUnit (v.2.1,0) = 0 := rfl
    rw [z]
    obtain ⟨p,eq⟩ := factUnit read.real (C ⬝ᵥ h.K0 *ᵥ h.beta J.val B.proposal)
    refine ⟨p,.inl rfl,?_⟩
    simp only [readUnits,eq,show (@unitOf n m 0) = 0 from funext unitOf_zero,add_zero]
  obtain ⟨nz,name,w⟩ := info
  simp only [select,ite_eq_right nz,name,Index.coefficient_eq ok busy,raw_eq shown w,
    brief,extraAtom,smul_dotProduct,test_atom,smul_eq_mul]
  refine ⟨(factUnit read.real _).1,(factUnit (focus_primary factor) _).1,?_⟩
  simp only [readUnits,(factUnit read.real _).2,(factUnit (focus_primary factor) _).2]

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


def detail (V : Edition) (o : ℕ) : Offering.Details :=
  (Index.listed V.2.1.1 V.2.1.2.2.1 o).2.2.1

def pickAt (L : Library) (D : Navigation.Atlas) (V : Edition) (l : Legend) : Paper :=
  let detailAt := detail V l.1.1
  let q := rapidIndex ((L.1.2.2,D.2.2.1),D.1.2,detailAt.1.2,l.2.2.1)
  let ix := Index.key D.1.2 l.1.1 q l.2.2.2
  (Index.listed V.2.1.1 V.2.1.2.2.2 ix).2.2.2

theorem count_eq (s : Authorized flag B σ V) (J : h.Peak) :
    (detail V (h.topID J)).2.2.2 = B.count (.inl J) := by
  rw [detail,s.book]
  exact (Index.shell_data s.ready.printed J).1

theorem gate_info (s : Authorized flag B σ V) (busy : 0 < B.count (.inl J)) :
    ∃ y, h.Readable J.val B.proposal y ∧
      (detail V (h.topID J)).1.2 = num (B.anchor J busy) ∧
      (detail V (h.topID J)).2.1 = num y := by
  rw [detail,s.book]
  obtain ⟨y,lit,a,b,_⟩ := (Index.shell_data s.ready.printed J).2 busy
  exact ⟨y,lit,a,b⟩

theorem level_lt (sh : Budget.Shape n m k) (sc : h.scanned J j x) :
    h.level x < span n m := by
  have le := (h.member_bound (h.peak J) sc.1).trans (sh.short.trans (Nat.sqrt_le_self _))
  have := span_room n m
  rw [Tour.room_eq] at this
  omega

attribute [local irreducible] rapid

theorem meetAt (base : Base h L P) (kit : Built h D₀)
    (s : Authorized flag B σ V) (busy : 0 < B.count (.inl J)) (sc : h.scanned J j x)
    (meet : h.Junction J.val (B.anchor J busy) x i) :
    ∃ f, h.Factor i B.proposal (h.level x) f ∧
      Speaks h (pickAt L D₀ V ((h.topID J,j,true),3,num x,h.level x)) f := by
  obtain ⟨_,_,anchor,_⟩ := gate_info s busy
  have site : Site h J.val (B.anchor J busy) i := ⟨meet.keep,meet.sub,meet.meet.1⟩
  have eq : L.1.2.2 = h.charts := by rw [base.lib.source];rfl
  simp only [pickAt,anchor,rapidIndex,eq,kit.fast_eq base.size meet,s.book]
  rw [kit.init,Navigation.header]
  rcases Index.byQuestion s.ready.printed busy site (level_lt base.size sc) with
    ⟨yes,x,E,f,a,b⟩|⟨no,f⟩
  · exact ⟨_,f,yes,a,b⟩
  exact ⟨_,f,no⟩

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


def running (V : Edition) (l : Legend) :=
  decide (0 < l.1.1) && decide (0 < (detail V l.1.1).2.2.2)
def mainExit (V : Edition) (l : Legend) :=
  running V l && l.1.2.2 && decide (l.2.1 = 3)
def privateIn (V : Edition) (l : Legend) :=
  running V l && (!l.1.2.2) && decide (l.1.2.1 = (detail V l.1.1).2.2.2+1)
def choose (V : Edition) (l : Legend) (u : Plugs.Units) : Plugs.Units :=
  if mainExit V l then u else
    if privateIn V l then ((detail V l.1.1).2.1,0) else (0,0)

def residue (L : Library) (D : Navigation.Atlas) (R : Array Tree.Row)
    (V : Edition) (l : Legend) (u : Plugs.Units) (w : Bit) :=
  select R V.2.1.1 V.2.1.2.1 l.1.1 (detail V l.1.1).2.1 u (pickAt L D V l) w

def briefAt (L : Library) (D : Navigation.Atlas) (R : Array Tree.Row)
    (V : Edition) (l : Legend) (u : Plugs.Units) :=
  residue L D R V l u (Measure.single V.1 l.1.1 R u V.2.2.1)

def shortAt (L : Library) (D : Navigation.Atlas) (R : Array Tree.Row)
    (V : Edition) (l : Legend) (u : Plugs.Units) :=
  choose V l (briefAt L D R V l u)

def Shape (B : h.Bag) (c : h.Terminal) (o : Option h.Peak) (long : Bool) :=
  ∀ J, o = some J → h.age c = 2*k+1 - B.height J ∨ (long = true ∧ B.height J < h.age c)

structure Reply (B : h.Bag) (c : h.Terminal) (s : ℕ) (long : Bool) (u : Plugs.Units) : Prop where
  short : ∃ o X, B.SparseVersion c o X ∧ h.Shows u X ∧ Shape B c o long
  full : long = true → ∃ J, 0 < B.count (.inl J) ∧ s = h.topID J ∧
    against B J (h.stencil c) = B.offset c

theorem Reply.zero {s : ℕ} (v : B.SparseVersion c none 0) :
    Reply B c s false (0,0) :=
  ⟨⟨_,_,v,h.shows_nil,by intro j eq;cases eq⟩,by intro eq; cases eq⟩

theorem gate_selected (base : Base h L P) (kit : Built h D₀)
    (s : Authorized flag B σ V) (busy : 0 < B.count (.inl J))
    (sc : h.scanned J j x) (new : B.count (.inl J) < j) (perm : B.permits J x)
    (shown : h.Shows z₁ (h.stencil (h.exitAt J j x b))) :
    let l : Legend := ((h.topID J,j,true),3,num x,h.level x)
    Reply B (h.exitAt J j x b) (h.topID J) true (briefAt L D₀ a.rows V l z₁) := by
  obtain ⟨y,read,_,yid⟩ := gate_info s busy
  obtain ⟨u,meet⟩ := h.junction_exists (h.peak J).1 (mem_inter.mp (B.anchor_mem busy)).1 sc.1
  obtain ⟨f,factor,speaks⟩ := meetAt base kit s busy sc meet
  have keys := B.exit_keys busy sc new perm read meet factor b
  have sparse : B.SparseVersion (h.exitAt J j x b) (some J) (B.shortExit J j x b y f) :=
    ⟨B.exit_version base.lineage busy sc new perm read meet factor b,.inr rfl,keys.two _⟩
  refine ⟨⟨_,_,sparse,?_,?_⟩,fun _ => ⟨J,busy,rfl,against_offset _ _ _ (busy.trans new) _⟩⟩
  · simp only [briefAt,residue,yid,s.book,s.ready.single busy shown]
    exact brief_shown s.ready.printed busy read factor speaks shown
  intro K eq
  obtain rfl := Option.some.inj eq
  right
  rw [h.exit_age sc (busy.trans new),B.height_target]
  exact ⟨rfl,B.later_exit sc new⟩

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


theorem private_eq (s : Authorized flag B σ V)
    (key : l.1 = (h.topID J,j,false)) :
    privateIn V l = true ↔ 0 < B.count (.inl J) ∧ j = B.count (.inl J)+1 := by
  simp [privateIn,running,key,count_eq s,h.id_pos]

theorem pin_selected (base : Base h L P)
    (s : Authorized flag B σ V) (key : l.1 = (h.topID J,j,false))
    (new : B.count (.inl J) < j) (permit : B.OpenProbe (h.inlet (.inl J) j))
    (z : Plugs.Units) :
    Reply B (h.inlet (.inl J) j) l.1.1 (mainExit V l) (choose V l z) := by
  have block : mainExit V l = false := by simp [mainExit,key]
  rw [choose,block,ite_eq_right (by decide : false ≠ true)]
  split
  next take =>
    obtain ⟨busy,rfl⟩ := (private_eq s key).mp take
    obtain ⟨u,read,_,eq⟩ := gate_info s busy
    rw [key,eq]
    refine ⟨⟨_,_,B.successor base.lineage busy (permit rfl) read,pointShown read.real,?_⟩,
      by intro eq;cases eq⟩
    intro K h
    obtain rfl := Option.some.inj h
    exact .inl (B.spent_age _)
  next no =>
    exact Reply.zero (B.unused_pin new (mt (private_eq s key).mpr no))

attribute [local irreducible] briefAt residue

theorem Role.answer (r : Role B c l) (base : Base h L P)
    (kit : Built h D₀) (s : Authorized flag B σ V) (raw : h.Shows z₁ (h.stencil c)) :
    Reply B c l.1.1 (mainExit V l) (shortAt L D₀ a.rows V l z₁) := by
  unfold shortAt
  cases r with
  | plain out nil =>
    simp [choose,privateIn,mainExit,running,out]
    exact Reply.zero (B.zero_version nil)
  | pin key new permit => exact pin_selected base s key new permit _
  | @silent J j l b key muted pos =>
    simp [choose,privateIn,mainExit,muted,key]
    exact Reply.zero (B.empty_symbol J j b pos)
  | @scan J j x b sc new permit =>
    by_cases busy : 0 < B.count (.inl J)
    · simp [choose,mainExit,running,h.id_pos,count_eq s,busy]
      exact gate_selected base kit s busy sc new permit raw
    · simp [choose,mainExit,running,h.id_pos,count_eq s,busy,privateIn]
      exact Reply.zero (B.vacant_exit (Nat.eq_zero_of_not_pos busy) j _)

theorem Shape.apart {o₁ o₂ : Option h.Peak} {b : Bool}
    (left : Shape B c₁ o₁ b) (right : Shape B c₂ o₂ false)
    (tie : h.age c₁ + h.age c₂ = 2*k+1) : Bag.Separated o₁ o₂ := by
  intro J u v
  have a := left J u
  have b := right J v
  rcases b with b|⟨e,_⟩
  · rcases a with a|⟨_,a⟩ <;> omega
  cases e

end GMP.Panels.Thick.Correct
