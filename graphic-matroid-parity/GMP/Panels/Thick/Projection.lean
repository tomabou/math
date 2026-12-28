import GMP.Panels.Thick.Signed

/-!
# Homogeneous representatives of a sparse version

Projecting a legal vector to a base colour preserves the level
condition on its face, as the directed contact graph is bipartite.
Transpose this projection across the annihilator pairing.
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


open UMP.Frozen UMP.Cover

def painted (_h : FrozenChart G s t k a) (b : Bool) (C : SignalSpace n m) : SignalSpace n m :=
  fun x => if (config G.matrix s).base x = b then 0 else C x

theorem painted_nz (nz : h.painted b C x ≠ 0) :
    (config G.matrix s).base x ≠ b ∧ C x ≠ 0 := by
  unfold painted at nz
  split at nz
  · contradiction
  exact ⟨by assumption,nz⟩

theorem face_painted (h : FrozenChart G s t k a) (b : Bool) (C : SignalSpace n m) (x : Node n m) :
    Harmonic.face t (h.painted b C) x =
      if (config G.matrix s).base x = b then Harmonic.face t C x else 0 := by
  unfold Harmonic.face
  trans ∑ z, if (config G.matrix s).base x = b then Pf.contact t x z * C z else 0
  swap; · simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  apply sum_congr rfl
  intro z _
  by_cases off : Pf.contact t x z = 0
  · rw [off,zero_mul,zero_mul,ite_self]
  have edge : Adj t.A x z := by
    by_contra no
    exact off (Physical.zero no)
  have opp := (history_core _ h.ok).bi.flip edge
  unfold painted
  cases b <;> cases u : (config G.matrix s).base x <;>
    cases v : (config G.matrix s).base z <;> simp [u,v] at opp ⊢

theorem Legal.paint {h : FrozenChart G s t k a} (ok : h.Legal i Q j C) (b : Bool) :
    h.Legal i Q j (h.painted b C) := by
  refine ⟨fun x nz => ok.inside x (painted_nz nz).2,?_,?_⟩
  · intro e me; rw [face_painted,ok.killed e me,ite_self]
  intro x mx nz
  apply ok.grade x mx
  exact fun eq => nz (by rw [face_painted,eq,ite_self])

theorem painted_dot (h : FrozenChart G s t k a) (b : Bool) (C E : SignalSpace n m) :
    h.painted b C ⬝ᵥ h.majorPart E = C ⬝ᵥ h.majorPart (h.painted b E) := by
  apply sum_congr rfl
  intro x _
  by_cases m : h.major x <;> by_cases s : (config G.matrix s).base x = b <;>
    simp [painted,majorPart,m,s]

namespace Bag

theorem Discrepancy.paint (o : B.Discrepancy J j C) (b : Bool) :
    B.Discrepancy J j (h.painted b C) := by
  refine ⟨o.high,fun x nz => o.within x (painted_nz nz).2,?_⟩
  intro E l
  rw [painted_dot]; exact o.vanish _ (l.paint b)

variable {tag : Option h.Peak}

theorem Version.paint (v : B.Version c tag C) (line : Change.Lineage G.matrix s t h.code) :
    B.Version c tag (h.painted (h.polarity c) C) := by
  have same : h.painted (h.polarity c) (B.offset c) = B.offset c := by
    funext x
    by_cases nz : B.offset c x = 0
    · simp [painted,nz]
    rw [painted,ite_eq_right (B.offset_side line nz)]
  cases v with
  | full => rw [same]; exact .full
  | localize d =>
    apply Version.localize
    have add : h.painted (h.polarity c) (C+B.offset c) =
        h.painted (h.polarity c) C + h.painted (h.polarity c) (B.offset c) := by
      funext x; simp only [painted,Pi.add_apply]; split <;> simp
    have := d.paint (h.polarity c)
    rwa [add,same] at this

theorem SparseVersion.paint (v : B.SparseVersion c tag C)
    (line : Change.Lineage G.matrix s t h.code) :
    B.SparseVersion c tag (h.painted (h.polarity c) C) := by
  refine ⟨v.ver.paint line,v.shell,(card_le_card ?_).trans v.small⟩
  intro x mx
  exact mem_filter.mpr ⟨mem_univ _,(painted_nz (mem_filter.mp mx).2).2⟩

end Bag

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


open Thick

def trimmed (test : ℕ → Bool) (u : Plugs.Units) : Plugs.Units :=
  (if test u.1 then 0 else u.1,if test u.2 then 0 else u.2)

theorem trim_at (t : ℕ → Bool) (i : ℕ) (x : Node n m) :
    unitOf (if t i then 0 else i) x = if t (num x) then 0 else unitOf i x := by
  by_cases eq : i = num x
  · subst i; split <;> simp
  have zero : unitOf i x = 0 := ite_eq_right eq
  split_ifs <;> simp [zero]

theorem Shows.trim (v : h.Shows u C) (test : ℕ → Bool)
    (value : ∀ x, (if test (num x) then 0 else C x) = E x) :
    h.Shows (trimmed test u) E := by
  constructor
  · unfold trimmed; dsimp only; split
    · exact .inl rfl
    exact v.left
  · unfold trimmed; dsimp only; split
    · exact .inl rfl
    exact v.right
  funext x
  rw [← value x,v.value]
  simp only [trimmed,readUnits,Pi.add_apply,trim_at]
  split <;> simp

def firstSide (rows : Array Tree.Row) (b : Bool) (i : ℕ) :=
  decide ((Tree.row rows i).1 = b)

theorem paint_marks (seen : h.Shows u C) {tag : Option h.Peak} (v : B.Version c tag C) :
    h.Shows (trimmed (firstSide a.rows (h.polarity c)) u) (h.painted (h.polarity c) C) := by
  apply seen.trim
  intro x
  by_cases nz : C x = 0
  · simp [painted,nz]
  have ok := B.U_ground (v.primary nz)
  rw [firstSide,Bag.chart_side (h := h) h.chart,h.ground_side ok,painted]
  simp

theorem painted_side {tag : Option h.Peak} (v : B.Version c tag C)
    (nz : h.painted (h.polarity c) C x ≠ 0) :
    Ground h.roots x ∧ B.basisFlag x = h.polarity c := by
  obtain ⟨no,hit⟩ := painted_nz nz
  have gnd := B.U_ground (v.primary hit)
  have diff := (B.swap_iff _).mp (v.primary hit)
  rw [h.ground_side gnd] at diff
  refine ⟨gnd,?_⟩
  cases a : (config G.matrix s).base x <;> rw [a] at no diff <;>
    simp at no diff <;> exact diff.trans no.symm

theorem badge_flag (v : Thick.Allowed B b e u) :
    h.polarity (h.socket b e) = decide (h.rank e.row % 2 = 0) := by
  have live := B.admit_socket (e := e) rfl v.live b v.shape
  rw [live.unused.polarity_eq]
  have ord : h.age (h.socket b e) % 2 = h.rank e.row % 2 := by
    cases b with
    | true => exact congrArg (· % 2) (h.lower_age e.row e.actual)
    | false =>
      change h.age (h.upper e.row e.actual) % 2 = _
      have := h.upper_age (v.shape rfl) e.actual
      omega
  rw [ord]

def publish (rows : Array Tree.Row) (test : ℕ → Bool) (b : Bool) (u v : Plugs.Units) :
    Thick.Four :=
  (Cords.sign (b,trimmed test u),Cords.sign (b,trimmed (firstSide rows b) v))

theorem publish_signed (rows : Array Tree.Row) (test : ℕ → Bool) (b : Bool)
    (u v : Plugs.Units) :
    Cords.Uniform (publish rows test b u v).1 b ∧ Cords.Uniform (publish rows test b u v).2 b :=
  ⟨Cords.same _ _,Cords.same _ _⟩

theorem publish_spec {test : ℕ → Bool} {tag : Option h.Peak}
    (lib : Valid h L) (l : Thick.Allowed B b e u)
    (has : ∀ x, test (num x) = true ↔ x ∈ B.U)
    (sv : B.SparseVersion (h.socket b e) tag C) (shown : h.Shows v C) :
    Thick.Result B (h.socket b e)
      (publish a.rows test (decide (h.rank e.row % 2 = 0)) u v) := by
  rw [← badge_flag l]
  have live := (B.admit_socket (e := e) rfl l.live b l.shape).unused
  refine ⟨B.as_pair ?_ ?_,tag,_,sv.paint lib.lineage,
    B.as_pair (paint_marks shown sv.ver) (fun _ nz => painted_side sv.ver nz)⟩
  · apply l.shows.trim
    intro x; simp only [Refresh.mix,has x,Pi.zero_apply]
  intro x nz
  have mx : x ∉ B.U := by
    intro h
    exact nz (by rw [Refresh.mix,ite_eq_left h,Pi.zero_apply])
  rw [Refresh.mix,ite_eq_right mx] at nz
  rw [live.polarity_eq]
  exact B.lifted_side lib live (by rw [Bag.lifted,Refresh.mix,ite_eq_right mx]; exact nz)

end GMP.Panels.FrozenChart
