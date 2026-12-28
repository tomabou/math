import GMP.Panels.Thick.Interface
import GMP.Correction.Other

/-!
# Initial contacts and at most two exceptional pivots

The raw test uses two pairs of permanent tokens. The mark of a
terminal determines the adjustment. Within a fixed rank a positive
shell mark permits only one pivot of each direction over all days.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {a₀ : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
open GMP.Contact GMP.Cords
variable {u v : Plugs.Units} {ε : Bool} {l : ℕ}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

theorem first_couple (lib : Trail.Valid h L) (ready : h.allocatedRow e.row)
    (atTop : b = false → 0 < h.rank e.row)
    (shown : h.Shows u (h.stencil (h.socket b e))) :
    h.emptyBag.Carries (Cords.sign (decide (h.rank e.row % 2 = 0),u))
      (h.stencil (h.socket b e)) := by
  have live := (h.empty_live false e.row).mpr ready
  have left := h.emptyBag.admit_socket (e := e) rfl live b atTop
  have ord : h.age (h.socket b e) % 2 = h.rank e.row % 2 := by
    cases b with
    | true => exact congrArg (· % 2) (h.lower_age e.row e.actual)
    | false =>
      change h.age (h.upper e.row e.actual) % 2 = _
      have := h.upper_age (atTop rfl) e.actual
      omega
  refine h.emptyBag.as_pair shown ?_
  intro x nz
  rw [← left.lifted_stencil lib] at nz
  rw [← ord]
  exact h.emptyBag.lifted_side lib left.unused nz

theorem first_raw (lib : Trail.Valid h L) (realized : Tour.Realizes G h.emptyBag.activeAt rot rank)
    (left : h.allocatedRow e.row) (right : h.allocatedRow f.row)
    (high : h.rank e.row = d+1) (low : h.rank f.row = d)
    (l : h.Shows u (h.stencil (h.upperPort e))) (r : h.Shows v (h.stencil (h.lowerPort f))) :
    h.rawProduct (h.upperPort e) (h.lowerPort f) =
      Cords.touch rank (Cords.leaves (n,Cords.sign (decide (d%2 = 0),v)))
        (Cords.leaves (n,Cords.sign (decide ((d+1)%2 = 0),u))) := by
  have pos : 0 < h.rank e.row := by omega
  have tie : h.age (h.upperPort e) + h.age (h.lowerPort f) = 2*k+1 := by
    change h.age (h.upper e.row e.actual) + h.age (h.lowerFace f.row f.actual) = _
    rw [h.lower_age]
    have := h.upper_age pos e.actual
    omega
  have a : h.emptyBag.Admitted false (h.upperPort e) :=
    h.emptyBag.admit_socket (e := e) rfl ((h.empty_live false _).mpr left) false (fun _ => pos)
  have z : h.emptyBag.Admitted false (h.lowerPort f) :=
    h.emptyBag.admit_socket (e := f) rfl ((h.empty_live false _).mpr right) true (by simp)
  have x := first_couple (b := false) (e := e) lib left (fun _ => pos) l
  have y := first_couple (b := true) (e := f) lib right (by simp) r
  rw [high] at x
  rw [low] at y
  have turn : (!decide ((d+1)%2 = 0)) = decide (d%2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  rw [h.emptyBag.touch_product realized x y (Cords.same _ _) (by rw [turn]; exact Cords.same _ _)]
  have eq := a.formula z lib tie
  rw [h.empty_table] at eq
  exact (show ∀ a b c : Bit, a = b + (a+c) → c = b by decide) _ _ _ eq

theorem first_entry (ε : Bool) (_bound : d < k+1)
    (left : h.allocatedRow e.row) (right : h.allocatedRow f.row)
    (high : h.rank e.row = d+1) (low : h.rank f.row = d) :
    (h.emptyBag.view ε).physical.A e f = h.plate (h.upperPort e) (h.lowerPort f) := by
  rw [(h.emptyBag.view ε).adjacent (i := d) (e := e) (f := f)
    ⟨(h.empty_live ε _).mpr left,high⟩ ⟨(h.empty_live ε _).mpr right,low⟩]
  exact congrArg (fun A : h.Plate => A (h.upperPort e) (h.lowerPort f)) h.empty_table

theorem first_pair (ε : Bool) (bound : d < k+1)
    (lib : Trail.Valid h L) (realized : Tour.Realizes G h.emptyBag.activeAt rot rank)
    (left : h.allocatedRow e.row) (right : h.allocatedRow f.row)
    (high : h.rank e.row = d+1) (low : h.rank f.row = d)
    (l : h.Shows u (h.stencil (h.upperPort e))) (r : h.Shows v (h.stencil (h.lowerPort f))) :
    (h.emptyBag.view ε).physical.A e f =
      Contact.joinAt (h.upTag e.row,h.loTag f.row,
        Cords.touch rank (Cords.leaves (n,Cords.sign (decide (d%2 = 0),v)))
          (Cords.leaves (n,Cords.sign (decide ((d+1)%2 = 0),u)))) := by
  have pos : 0 < h.rank e.row := by omega
  have a : h.Named (h.upperPort e) (h.upTag e.row) :=
    h.socket_named (e := e) rfl left false (fun _ => pos)
  have z : h.Named (h.lowerPort f) (h.loTag f.row) :=
    h.socket_named (e := f) rfl right true (by simp)
  have tie : h.age (h.upperPort e) + h.age (h.lowerPort f) = 2*k+1 := by
    change h.age (h.upper e.row e.actual) + h.age (h.lowerFace f.row f.actual) = _
    rw [h.lower_age]
    have := h.upper_age pos e.actual
    omega
  rw [first_entry ε bound left right high low,← first_raw lib realized left right high low l r,
    a.joined z tie]
end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {a₀ : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
open GMP.Contact GMP.Cords
variable {u v : Plugs.Units} {ε : Bool} {l : ℕ}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

theorem first_apart (left : h.allocatedRow e.row) (right : h.allocatedRow f.row)
    (grade : h.rank e.row = h.rank f.row+1) (far : h.Apart e.row f.row) :
    h.plate (h.upperPort e) (h.lowerPort f) =
      h.rawProduct (h.upperPort e) (h.lowerPort f) := by
  have pos : 0 < h.rank e.row := by omega
  have a : h.Named (h.upperPort e) (h.upTag e.row) :=
    h.socket_named (e := e) rfl left false (fun _ => pos)
  have z : h.Named (h.lowerPort f) (h.loTag f.row) :=
    h.socket_named (e := f) rfl right true (by simp)
  have tie : h.age (h.upperPort e) + h.age (h.lowerPort f) = 2*k+1 := by
    change h.age (h.upper e.row e.actual) + h.age (h.lowerFace f.row f.actual) = _
    rw [h.lower_age]
    have := h.upper_age pos e.actual
    omega
  rw [← a.joined z tie]
  cases hit : Contact.late (h.upTag e.row)
  · cases sec : Contact.late (h.loTag f.row)
    · have sep : Contact.common (h.upTag e.row) (h.loTag f.row) = false := by
        rcases far with absent|ne
        · simp [Contact.common,upTag,absent]
        simp [Contact.common,upTag,loTag,Ne.symm ne]
      simp [joinAt,hit,sec,sep]
    have off : Contact.link (h.loTag f.row) (h.upTag e.row) = 0 := by
      obtain ⟨J,j,_,_,_,eq⟩ := z.postponed sec
      have nz : h.crest f.row ≠ 0 := ne_of_eq_of_ne (congrArg (fun m : Mark => m.1) eq) (h.id_pos J).ne'
      have ne : h.crest f.row ≠ h.crest e.row := by
        rcases far with blank|ne
        · rwa [blank]
        exact ne
      simp [Contact.link,upTag,loTag,ne]
    simp only [joinAt,hit,sec,Bool.false_eq_true,ite_false,ite_true,off,h.factor_raw]
    simp [h.postponed_signal z sec]
  have off : Contact.link (h.upTag e.row) (h.loTag f.row) = 0 := by
    obtain ⟨J,j,_,_,_,eq⟩ := a.postponed hit
    have nz : h.crest e.row ≠ 0 := ne_of_eq_of_ne (congrArg (fun m : Mark => m.1) eq) (h.id_pos J).ne'
    have ne := far.resolve_left nz
    simp [Contact.link,upTag,loTag,Ne.symm ne]
  simp only [joinAt,hit,ite_true,off,h.factor_raw]
  simp [h.postponed_signal a hit]

theorem first_pair_away (ε : Bool) (bound : d < k+1)
    (lib : Trail.Valid h L) (realized : Tour.Realizes G h.emptyBag.activeAt rot rank)
    (left : h.allocatedRow e.row) (right : h.allocatedRow f.row)
    (high : h.rank e.row = d+1) (low : h.rank f.row = d)
    (l : h.Shows u (h.stencil (h.upperPort e))) (r : h.Shows v (h.stencil (h.lowerPort f)))
    (far : h.Apart e.row f.row) :
    (h.emptyBag.view ε).physical.A e f =
      Cords.touch rank (Cords.leaves (n,Cords.sign (decide (d%2 = 0),v)))
        (Cords.leaves (n,Cords.sign (decide ((d+1)%2 = 0),u))) := by
  rw [first_entry ε bound left right high low,first_apart left right (by omega) far,
    first_raw lib realized left right high low l r]
end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {a₀ : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
open GMP.Contact GMP.Cords
variable {u v : Plugs.Units} {ε : Bool} {l : ℕ}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

theorem turn_age (read : h.unpack r = some (.inr a₀)) :
    h.birth a₀.group + a₀.step =
        (if Plugs.turn (h.word r) r.val then h.rank r else 2*k+2-h.rank r) ∧
      second r = (decide (h.rank r = k+1) && !Plugs.turn (h.word r) r.val) := by
  have switch : Plugs.turn (h.word r) r.val = true ↔
      h.lowExit a₀.group a₀.step ∧ second r = false := by
    rw [h.turn_iff,Scene.descends,h.word_of read,(h.draft_level a₀).2]
  have central := (h.ready read).2
  have bound := (h.extent a₀.live).2
  rw [h.degree read]
  unfold indexLevel inAltitude altitude at central ⊢
  unfold lowExit altitude at switch
  cases tail : second r <;> cases flag : Plugs.turn (h.word r) r.val <;>
    simp [tail,flag] at switch central ⊢ <;> omega

theorem same_turned (l : h.allocatedRow r) (s₀ : h.allocatedRow w)
    (big : h.rank r = h.rank w) (stamp : h.crest r = h.crest w)
    (pos : 0 < h.crest r)
    (turn : Plugs.turn (h.word r) r.val = Plugs.turn (h.word w) w.val) :
    h.same r w := by
  obtain ⟨J,⟨u,a,p⟩,tag⟩ := h.mouth_of_crest l pos
  obtain ⟨v,c,q⟩ := (h.crest_iff s₀).mp (stamp.symm.trans tag)
  have l₀ := turn_age a
  have r₀ := turn_age c
  rw [p,big,turn] at l₀
  rw [q] at r₀
  have step := Nat.add_left_cancel (l₀.1.trans r₀.1.symm)
  rw [same,h.chief_of a,h.chief_of c,p,q,step,l₀.2.trans r₀.2.symm]
end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {a₀ : h.Draft}
  {rot rank : ℕ → ℕ}

open GMP.Plugs GMP.Cost GMP.Refresh GMP.Rays GMP.Reduction.ArrayCode GMP.Queries
open GMP.Near.Fixed

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
variable {W E₀ : Type} {ask : Shelf.Get W} {reader : E₀ → Digit} {w₀ : W} {e₀ : E₀}
  {P : Tour.Points} {T : h.Itinerary} {ℓ : Tracks.Ledger G} {p₀ c₀ d₀ : ℕ}
  {e f : h.Badge} {Q : UMP.Selection m}
open GMP.Contact GMP.Cords
variable {u v : Plugs.Units} {ε : Bool} {l : ℕ}
attribute [local irreducible] FrozenChart.pack FrozenChart.charts

theorem Bag.erased {β : Fin 2} (Y : (B.view ε).Day Z) (bound : i ≤ k+1)
    (same : h.same (rowOf Z β i) r) : ¬(B.next Y).sense ε r := by
  cases i with
  | zero =>
    rw [h.source_single (Y.source_read β) same]
    exact B.next_source Y β
  | succ i =>
    have level := (h.same_level same).symm.trans (Y.row β bound).2
    obtain ⟨a,read⟩ := h.unpack_draft (r := r) (by omega)
    obtain ⟨_,g,q⟩ := h.same_drafts same (Y.read β ⟨i,bound⟩) read
    intro active
    have gap := (((B.next Y).at_draft read).mp active).1
    rw [g,q] at gap
    exact gap.not_ge (B.reached Y β ⟨i,bound⟩)

namespace Itinerary.Travels

variable (tr : T.Travels ε B ℓ)
include tr

theorem old_slots {α β : Fin 2} (bound : d ≤ k+1) (lt : i < j) (len : j < ℓ.time) :
    ¬h.same (rowOf (T.rows i) α d) (rowOf (T.rows j) β d) := by
  obtain ⟨Y,eq⟩ := tr.step i (lt.trans len)
  obtain ⟨W,_⟩ := tr.step j len
  have live := tr.live lt len.le (W.row β bound).1
  rw [eq] at live
  exact fun same => Bag.erased Y bound same live

theorem pivot_unique {x y : Fin ℓ.time × Fin 2} (bound : d ≤ k+1)
    (same : h.same (rowOf (T.rows x.1.val) x.2 d) (rowOf (T.rows y.1.val) y.2 d)) : x = y := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change h.same (rowOf (T.rows i.val) u d) (rowOf (T.rows j.val) v d) at same
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (tr.old_slots bound lt j.isLt same).elim
  · obtain ⟨Y,_⟩ := tr.step i i.isLt
    have apart := Y.at_rank bound
    fin_cases u <;> fin_cases v
    · rfl
    · exact (apart same).elim
    · exact (apart same.symm).elim
    rfl
  exact (tr.old_slots bound gt i.isLt same.symm).elim

theorem color_injective {M : ℕ} {x y : Fin ℓ.time × Fin 2} (bound : d ≤ k+1)
    (pos : 0 < M)
    (left : h.crest (rowOf (T.rows x.1.val) x.2 d) = M)
    (right : h.crest (rowOf (T.rows y.1.val) y.2 d) = M)
    (eq : (h.loTag (rowOf (T.rows x.1.val) x.2 d)).2.2 =
      (h.loTag (rowOf (T.rows y.1.val) y.2 d)).2.2) : x = y := by
  obtain ⟨Y,_⟩ := tr.step x.1.val x.1.isLt
  obtain ⟨W,_⟩ := tr.step y.1.val y.1.isLt
  obtain ⟨a,l⟩ := Y.row x.2 bound
  obtain ⟨b,r⟩ := W.row y.2 bound
  exact tr.pivot_unique bound
    (same_turned ((T.spot x.1.val).known a) ((T.spot y.1.val).known b) (l.trans r.symm)
      (left.trans right.symm) (by rw [left]; exact pos) eq)

theorem sparse_color {M : ℕ} (bound : d < k+1) (b : Bool) (pos : 0 < M) :
    (Finset.univ.filter (fun i : Fin ℓ.time × Fin 2 =>
      h.crest (rowOf (T.rows i.1.val) i.2 (if b then d else d+1)) = M)).card ≤ 2 := by
  have le : (if b then d else d+1) ≤ k+1 := by split <;> omega
  refine le_trans ?_ (show (Finset.univ : Finset Bool).card ≤ 2 by simp)
  refine card_le_card_of_injOn
    (fun i => (h.loTag (rowOf (T.rows i.1.val) i.2 (if b then d else d+1))).2.2)
    (fun _ _ => mem_univ _) ?_
  intro x hx y hy eq
  exact tr.color_injective le pos (mem_filter.mp hx).2 (mem_filter.mp hy).2 eq

end Itinerary.Travels
end GMP.Panels.FrozenChart
