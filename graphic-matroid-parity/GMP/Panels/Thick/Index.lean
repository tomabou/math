import GMP.Panels.Thick.Print

/-!
# Sparse point, owner and turning-child indices

A zero index records absence. Occupied positions use one plus an offset into
the change log. Keeping the entire payload in this log ensures that the point
and vector of a non-unique turning witness come from the same choice.
-/

namespace GMP.Panels.Thick.Index

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
open GMP.Panels.Thick.Census
variable {A : Offering.Roll} {N : ℕ} {κ : Entry → ℕ}



def rowAt (A : Offering.Roll) (i : ℕ) := A[i]?.getD (Offering.blank 0)
def positions (κ : Entry → ℕ) (N : ℕ) (A : Offering.Roll) :=
  batch N (fun i => (κ (rowAt A i),i+1)) A.size
def chosen (A : Offering.Roll) (p : ℕ) :=
  if p = 0 then Offering.blank 0 else rowAt A (p-1)

theorem atIndex {i : ℕ} (hi : i < A.size) : rowAt A i ∈ A.toList := by
  rw [rowAt,Array.getElem?_eq_getElem hi,Option.getD_some]
  simp

theorem location {v : Entry} (hv : v ∈ A.toList) :
    ∃ i < A.size, rowAt A i = v := by
  obtain ⟨i,ok,eq⟩ := List.getElem_of_mem hv
  have lt : i < A.size := by simpa using ok
  refine ⟨i,lt,?_⟩
  rw [rowAt,Array.getElem?_eq_getElem lt,Option.getD_some]
  exact eq

theorem reached {q : ℕ} (κ : Entry → ℕ) (A : Offering.Roll) (bound : q < N) :
    let p := (positions κ N A).value q
    (p ≠ 0 ∧ chosen A p ∈ A.toList ∧ κ (chosen A p) = q) ∨
      (p = 0 ∧ ∀ v ∈ A.toList, κ v ≠ q) := by
  let P := fun p : ℕ => p ≠ 0 ∧ chosen A p ∈ A.toList ∧ κ (chosen A p) = q
  have ok (i : ℕ) (hi : i < A.size) (eq : κ (rowAt A i) = q) : P (i+1) := by
    simp only [P,chosen,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact ⟨by simp,atIndex hi,eq⟩
  apply Or.imp id _ (batch_mem (row := fun i => (κ (rowAt A i),i+1)) bound P ok)
  rintro ⟨e,r⟩
  refine ⟨e,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := location hv
  exact r i hi

theorem got {q : ℕ} (bound : q < N)
    (find : ∃ v ∈ A.toList, κ v = q) :
    let p := (positions κ N A).value q
    p ≠ 0 ∧ chosen A p ∈ A.toList ∧ κ (chosen A p) = q := by
  obtain ⟨v,m,e⟩ := find
  exact (reached κ A bound).resolve_right fun t => t.2 v m e

end GMP.Panels.Thick.Index

namespace GMP.Panels.Thick.Index

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation
open GMP.Panels.Thick.Offering
open GMP.Panels.Thick.Census
variable {A : Offering.Roll} {N : ℕ} {κ : Entry → ℕ}



abbrev Book := Sparse × Sparse × Sparse
def owner (v : Entry) := v.2.2.1.1.1
def key (n a b d : ℕ) := Grid.mix (Grid.mix a b n) d n
def slot (n : ℕ) (v : Entry) :=
  if v.2.2.2.1.2 < n then key n (owner v) v.2.2.2.1.1 v.2.2.2.1.2 else 0
def index (n : ℕ) (A : Offering.Roll) : Book :=
  (positions Prod.fst n A,positions owner n A,positions (slot n) (n*n*n) A)
def listed (A : Offering.Roll) (s : Sparse) (q : ℕ) :=
  chosen A (Geo.read (s,q))
def tally (s : Sparse) (q : ℕ) := decide (0 < Geo.read (s,q))

def readCode : Formula Bit (fun z : Offering.Roll × Sparse × ℕ =>
    listed z.1 z.2.1 z.2.2) := by
  unfold listed chosen rowAt Offering.blank noneHere
  fixed_formula [Geo.readFormula]

def tallyCode : Formula Bit (fun z : Sparse × ℕ => tally z.1 z.2) := by
  unfold tally
  fixed_formula [Geo.readFormula]

def bookCode (w : X → ℕ) {z : X → Offering.Roll}
    (size : View Bit n) (data : View Bit z) :
    Linear w (fun x => (z x).size) (fun x => index (n x) (z x)) := by
  let cnt := Code.fixed w (.length data)
  let cap := Code.fixed w (.pure .index size)
  let arg : View Bit (fun x : X × ℕ => (n x.1,z x.1,x.2)) :=
    .pair (.comp (.fst .arg) size) (.pair (.comp (.fst .arg) data) (.snd .arg))
  unfold index positions
  refine .both (batchCode cap cnt (.fixed _ ?_))
    (.both (batchCode cap cnt (.fixed _ ?_)) (batchCode (.fixed _ ?_) cnt (.fixed _ ?_)))
  · apply Formula.focus arg (f := fun x => ((rowAt x.2.1 x.2.2).1,x.2.2+1))
    unfold rowAt Offering.blank noneHere
    fixed_formula
  · apply Formula.focus arg (f := fun x => (owner (rowAt x.2.1 x.2.2),x.2.2+1))
    unfold owner rowAt Offering.blank noneHere
    fixed_formula
  · exact .mul (.mul (.pure .index size) (.pure .index size)) (.pure .index size)
  · apply Formula.focus arg (f := fun x => (slot x.1 (rowAt x.2.1 x.2.2),x.2.2+1))
    unfold slot key owner Grid.mix rowAt Offering.blank noneHere
    fixed_formula

end GMP.Panels.Thick.Index

namespace GMP.Panels.Thick.Index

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

theorem name_lt (x : Node n m) : num x < span n m := by
  have := Names.bound x
  have := span_chart n m
  omega

theorem id_lt (J : h.Peak) : h.topID J < span n m :=
  (h.top_inside _).trans (by have := span_chart n m; omega)

theorem cid_lt (hi : h.family.keep k i) : h.CutId i < span n m :=
  (h.cut_lt hi).trans (by have := span_chart n m; omega)

theorem named (ok : Printed B F.toList) (x : Node n m) :
    tally (index (span n m) F).1 (num x) ↔ x ∈ B.U := by
  unfold tally
  rw [decide_eq_true_eq]
  rcases reached Prod.fst F (name_lt x) with ⟨nz,hv,e⟩ | ⟨z,no⟩
  · obtain ⟨y,mem,eq⟩ := (ok.legal _ hv).2
    have := Names.injective (eq.symm.trans e)
    exact iff_of_true (Nat.pos_of_ne_zero nz) (this ▸ mem)
  · refine iff_of_false (Nat.not_lt_of_ge (Nat.le_of_eq z)) ?_
    intro m
    obtain ⟨v,hv,e⟩ := ok.cover _ m
    exact no v hv e

theorem classed (ok : Printed B F.toList) (hv : v ∈ F.toList)
    (eq : owner v = h.topID J) : ∃ c, reports B J c v := by
  rcases (ok.legal _ hv).1 with blank | ⟨K,c,t⟩
  · exact ((h.id_pos J).ne' (eq.symm.trans (congrArg owner blank))).elim
  obtain rfl := h.id_inj (t.label.symm.trans eq)
  exact ⟨c,t⟩

theorem present (busy : 0 < B.count (.inl J)) :
    (h.cluster J.val B.proposal).Nonempty := by
  obtain ⟨p,m⟩ := h.used_iff.mp (B.busy_used busy)
  exact ⟨.inl (p,false), h.original_real.mpr m⟩

theorem byShell (ok : Printed B F.toList) (busy : 0 < B.count (.inl J)) :
    reports B J busy (listed F (index (span n m) F).2.1 (h.topID J)) := by
  obtain ⟨x,m⟩ := present busy
  obtain ⟨v,hv,_,t⟩ := ok.issued _ busy _ m
  obtain ⟨_,g,e⟩ := got (κ := owner) (A := F) (id_lt J) ⟨v,hv,t.label⟩
  obtain ⟨_,t⟩ := classed ok g e
  exact t

theorem byName (ok : Printed B F.toList) (busy : 0 < B.count (.inl J))
    (mem : x ∈ h.cluster J.val B.proposal) :
    let r := listed F (index (span n m) F).1 (num x)
    owner r = h.topID J ∧ r.2.1 = h.beta J.val B.proposal x := by
  obtain ⟨v,hv,z,t⟩ := ok.issued _ busy _ mem
  obtain ⟨_,g,e⟩ := got (κ := Prod.fst) (A := F) (name_lt x) ⟨v,hv,z⟩
  have eq := List.inj_on_of_nodup_map ok.fresh g hv (e.trans z.symm)
  obtain ⟨y,_,b,l⟩ := t.point
  obtain rfl := Names.injective (b.symm.trans z)
  change listed F (index (span n m) F).1 (num y) = v at eq
  dsimp only
  rw [eq]
  exact ⟨t.label,l⟩

end GMP.Panels.Thick.Index

namespace GMP.Panels.Thick.Index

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

def coefficient (A : Offering.Roll) (s : Sparse) (a x : ℕ) : Bit :=
  let r := listed A s x
  if owner r = a then r.2.1 else 0

def coefCode : Formula Bit (fun z : Offering.Roll × Sparse × ℕ × ℕ =>
    coefficient z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold coefficient owner listed chosen rowAt Offering.blank noneHere
  fixed_formula [Near.Geo.readFormula]

theorem belongsTo (ok : Printed B F.toList) (eq : owner
    (listed F (index (span n m) F).1 (num x)) = h.topID J) :
    x ∈ h.cluster J.val B.proposal := by
  change owner (chosen F ((positions Prod.fst (span n m) F).value (num x))) = _ at eq
  rcases reached Prod.fst F (name_lt x) with ⟨_,hv,e⟩ | ⟨z,_⟩
  · obtain ⟨_,t⟩ := classed ok hv eq
    obtain ⟨y,hy,b,_⟩ := t.point
    exact Names.injective (b.symm.trans e) ▸ hy
  rw [z,chosen,ite_eq_left rfl] at eq
  exact ((h.id_pos J).ne' eq.symm).elim

theorem coefficient_eq (ok : Printed B F.toList) (busy : 0 < B.count (.inl J))
    (x : Node n m) : coefficient F (index (span n m) F).1 (h.topID J) (num x) =
      h.beta J.val B.proposal x := by
  unfold coefficient
  dsimp only
  split
  next eq => exact (byName ok busy (belongsTo ok eq)).2
  next ne =>
    symm
    by_contra nz
    exact ne (byName ok busy (h.beta_within (h.peak J).1 B.proposal _ nz)).1

theorem shell_data (ok : Printed B F.toList) (J : h.Peak) :
    let d := (listed F (index (span n m) F).2.1 (h.topID J)).2.2.1
    d.2.2.2 = B.count (.inl J) ∧ ∀ busy : 0 < B.count (.inl J), ∃ y,
      h.Readable J.val B.proposal y ∧ d.1.2 = num (B.anchor J busy) ∧
      d.2.1 = num y ∧ d.2.2.1 = B.height J := by
  dsimp only
  by_cases pos : 0 < B.count (.inl J)
  · obtain ⟨x,lit,e⟩ := (byShell ok pos).detail
    rw [e]
    exact ⟨rfl,fun _ => ⟨x,lit,rfl,rfl,(B.height_target J).symm⟩⟩
  rcases reached owner F (id_lt J) with ⟨_,hv,e⟩ | ⟨z,_⟩
  · exact (pos (classed ok hv e).choose).elim
  have eq : listed F (index (span n m) F).2.1 (h.topID J) = Offering.blank 0 := by
    change chosen F ((positions owner (span n m) F).value (h.topID J)) = _
    rw [z,chosen,ite_eq_left rfl]
  rw [eq]
  exact ⟨(Nat.eq_zero_of_not_pos pos).symm,fun yes => (pos yes).elim⟩

end GMP.Panels.Thick.Index

namespace GMP.Panels.Thick.Index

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

theorem positive_key {m a b f : ℕ} (bp : 0 < b) (bl : b < m) :
    0 < key m a b f := by
  unfold key Grid.mix
  exact Nat.add_pos_left (Nat.mul_pos (Nat.add_pos_right _ bp) (bp.trans bl)) _

theorem coded_lt (ok : Printed B F.toList) (hv : v ∈ F.toList) :
    v.2.2.2.1.1 < span n m := by
  by_cases z : v.2.2.2.1.1 = 0
  · rw [z]
    have := span_chart n m
    omega
  rcases (ok.legal _ hv).1 with blank | ⟨J,c,t⟩
  · exact (z (congrArg (fun v : Offering.Entry => v.2.2.2.1.1) blank)).elim
  obtain ⟨i,id,e,_⟩ := t.booked z
  rw [e]
  exact cid_lt id.valid

theorem key_iff (ok : Printed B F.toList) (hv : v ∈ F.toList) (hi : h.family.keep k i)
    (J : h.Peak) (bound : d < span n m) :
    slot (span n m) v = key (span n m) (h.topID J) (h.CutId i) d ↔
      owner v = h.topID J ∧ v.2.2.2.1 = (h.CutId i,d) := by
  unfold slot
  split
  next small =>
    rw [key,key,Grid.mix_inj small bound,Grid.mix_inj (coded_lt ok hv) (cid_lt hi)]
    simp only [and_assoc,Prod.ext_iff]
  next big =>
    have pos : 0 < h.CutId i := h.family.cid_pos _ _
    refine iff_of_false (positive_key pos (cid_lt hi)).ne ?_
    rintro ⟨_,e⟩
    exact big ((congrArg Prod.snd e).symm ▸ bound)

theorem byQuestion (ok : Printed B F.toList) (busy : 0 < B.count (.inl J))
    (site : Site h J.val (B.anchor J busy) i) (bound : d < span n m) :
    let q := key (span n m) (h.topID J) (h.CutId i) d
    let r := (listed F (index (span n m) F).2.2 q).2.2.2
    (r.1.1 ≠ 0 ∧ ∃ x E, h.Factor i B.proposal d (some (x,E)) ∧
      r.2.1 = num x ∧ h.Shows r.2.2 E) ∨
      (r.1.1 = 0 ∧ h.Factor i B.proposal d none) := by
  let q := key (span n m) (h.topID J) (h.CutId i) d
  let v := chosen F ((positions (slot (span n m)) (span n m * span n m * span n m) F).value q)
  have lt : q < span n m * span n m * span n m :=
    Grid.mix_lt (Grid.mix_lt (id_lt J) (cid_lt site.valid)) bound
  have pos : 0 < h.CutId i := h.family.cid_pos _ _
  rcases reached (slot (span n m)) F lt with ⟨_,hv,e⟩ | ⟨z,absent⟩
  · have ⟨o,eq⟩ := (key_iff ok hv site.valid J bound).mp e
    obtain ⟨_,t⟩ := classed ok hv o
    have p : v.2.2.2.1.1 ≠ 0 := (congrArg Prod.fst eq).trans_ne pos.ne'
    obtain ⟨j,sj,kj,x,E,r,u,g⟩ := t.booked p
    obtain rfl := h.frame.date.cid_inj sj.valid site.valid (kj.symm.trans (congrArg Prod.fst eq))
    have eq₂ : v.2.2.2.1.2 = d := congrArg Prod.snd eq
    refine .inl ⟨p,x,E,?_,u,g⟩
    rw [← eq₂]; exact r
  · have null : v = Offering.blank 0 := by unfold v; rw [z,chosen,ite_eq_left rfl]
    refine .inr ⟨congrArg (fun v : Offering.Entry => v.2.2.2.1.1) null,ok.missing J busy site ?_⟩
    intro a m e f
    exact absent _ m ((key_iff ok m site.valid J bound).mpr ⟨e,f⟩)

end GMP.Panels.Thick.Index
