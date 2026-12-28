import GMP.Bands.Safe
import GMP.Queries.Posts.Service

/-!
# The target of each geometric search

There are five possible requests. The first two ask for individual
columns. The third asks for a sum except when one column has a
confined support. The last two are the stages of a forced comparison.
-/

namespace GMP.Bands

open GMP.Cost GMP.Panels GMP.Near.Fixed

def select (z : ℕ × Bool × Bool) :=
  if z.1 = 4 then 0 else if z.1 = 3 then 1
  else if decide (z.1 = 2) && (z.2.1 || z.2.2) then 1 else z.1

def selectCode : Formula Bit select := by fixed_formula

theorem chosen (j : ℕ) (small : j ≤ 4) (a b : Bool) : select (j,a,b) ≤ 2 := by
  unfold select
  dsimp only
  split_ifs <;> omega

def classify (z : Bool × Bool) :=
  if z.1 then (true,false) else if z.2 then (true,true) else (false,false)

def classifyCode : Formula Bit classify := by fixed_formula

end GMP.Bands

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

namespace Bag

variable {h} (B : h.Bag)

open GMP.Queries
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch)
open Dispatch (lookup keys exclude)

variable {ban : Classes.Ban} {sel : ℕ} {U Y : Type} {proc : Posts.System U Y}
  {π : Posts.Plan proc (numRows n m)} {time : Posts.Date π} {driver : Posts.Control proc}

noncomputable def purpose (r w : Row n m) (sel : ℕ) :=
  Bands.select (sel,decide (B.Latched r),decide (B.Latched w))

noncomputable def verdict (r w : Row n m) :=
  Bands.classify (decide (B.forced r w),decide (B.forced w r))

def VisitAt (D : Front (Row n m)) (ban : Classes.Ban) (r : Row n m) :=
  ∀ w, Permitted D ban w → h.rank r = h.rank w+1 → B.Safe r w

structure Inquiry (ε : Bool) (D : Front (Row n m)) (r w : Row n m) (sel : ℕ)
    (ban : Classes.Ban) : Prop where
  refines : (B.view ε).initial.Refines D
  first : B.sense ε r
  second : B.sense ε w
  same : h.rank r = h.rank w
  high : 0 < h.rank r
  small : sel ≤ 4
  left : B.purpose r w sel ≠ 1 → B.VisitAt D ban r
  right : B.purpose r w sel ≠ 0 → B.VisitAt D ban w

theorem clear_call (low : (B.view ε).initial.Refines D₁) (live : B.sense ε r)
    (clear : B.Clear r) (ban : Classes.Ban) : B.VisitAt D₁ ban r :=
  fun _ open₁ level => B.closed_safe live (B.kept_at low open₁.1) level clear

theorem query_ordinary (low : (B.view ε).initial.Refines D₁)
    (l : B.sense ε r) (s : B.sense ε w)
    (same : h.rank r = h.rank w) (pos : 0 < h.rank r) (on : B.Mated r w)
    (a : ¬B.forced r w) (b : ¬B.forced w r)
    (small : sel ≤ 2) (ban : Classes.Ban) : B.Inquiry ε D₁ r w sel ban :=
  ⟨low,l,s,same,pos,by omega,fun _ => B.clear_call low l (B.protected_column on a) ban,
    fun _ => B.clear_call low s (B.protected_column
      (fun _ _ g => And.symm (on _ _ g)) b) ban⟩

theorem query_first (low : (B.view ε).initial.Refines D₁)
    (l : B.sense ε r) (s : B.sense ε w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (force : B.forced r w) :
    B.Inquiry ε D₁ r w 3 Dispatch.free := by
  have height : h.rank w = h.rank r-1+1 := by omega
  exact ⟨low,l,s,same,pos,by decide,fun bad => (bad rfl).elim,
    fun _ => B.clear_call low s (B.low_companion height (B.forced_latched force)) _⟩

theorem query_outside (low : (B.view ε).initial.Refines D₁)
    (l : B.sense ε r) (s : B.sense ε w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (force : B.forced r w)
    (nz : (B.view ε).virtual.A w r₃ ≠ 0) :
    B.Inquiry ε D₁ r w 4 (true,(D₁.tint r₃).val) := by
  refine ⟨low,l,s,same,pos,by decide,?_,fun bad => (bad rfl).elim⟩
  intro _ i allowed level
  exact B.forced_safe l (B.kept_at low allowed.1) level low force nz
    (fun eq => allowed.2 rfl (congrArg Fin.val eq))

end Bag
end GMP.Panels.FrozenChart

/-!
# Dispatching the five calls to one certified search routine
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {p : Decode R Y} {A : Board (Fin n)}
  {q : Request} {i j : Fin n} {sel : ℕ}

theorem witness (g : Ready x u p q ((lookup A u i j).column sel) (CorrectAt A u i j sel)) :
    Ready x u p q ((lookup A u i j).column sel) (WitnessAt u ((lookup A u i j).column sel)) := by
  refine ⟨g.1,?_⟩
  intro y a ok table
  obtain ⟨hits,h⟩ := g.2 y a ok table
  refine ⟨hits,h.issued,h.cover,?_⟩
  intro i valid r t
  obtain ⟨c,d,work,eq,⟨nz,val⟩,pay⟩ := h.report i valid r t
  exact ⟨c,d,work,eq,⟨nz,rfl,eq,rfl⟩,pay⟩

end GMP.Queries.Posts

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

namespace Bag

variable {h} (B : h.Bag)

open GMP.Queries
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch)
open Dispatch (lookup keys exclude)

variable {ban : Classes.Ban} {sel : ℕ} {U Y : Type} {proc : Posts.System U Y}
  {π : Posts.Plan proc (numRows n m)} {time : Posts.Date π} {driver : Posts.Control proc}

def Searched (ε : Bool) (time : Posts.Date π) (drv : Posts.Control proc)
    (D : Front (Row n m)) (r w : Row n m) (sel : ℕ) (ban : Classes.Ban) :=
  let A := (B.view ε).virtual
  let j := B.purpose r w sel
  Posts.Ready time D drv.read (keys A r w,sel,ban)
    ((lookup A D r w).column j) (CorrectAt A D r w j)

structure ExactSearch (ε : Bool) (time : Posts.Date π) (drv : Posts.Control proc) : Prop where
  run : ∀ D r w sel ban, B.Inquiry ε D r w sel ban →
    B.Searched ε time drv D r w sel ban
  mode : ∀ r w, B.sense ε r → B.sense ε w → h.rank r = h.rank w → 0 < h.rank r →
    ∀ y, time.config y → Reads drv.pair y (keys (B.view ε).virtual r w)
      (B.verdict r w) π.price

theorem request_target (low : (B.view ε).initial.Refines D₁) :
    sel = B.purpose r w sel ∨
      sel = 2 ∧ (lookup (B.view ε).virtual D₁ r w).Confined ∧ B.purpose r w sel = 1 ∨
      3 ≤ sel := by
  by_cases size : 3 ≤ sel
  · exact .inr (.inr size)
  by_cases choice : sel = 2 ∧ (B.Latched r ∨ B.Latched w)
  · refine .inr (.inl ⟨choice.1,?_,?_⟩)
    · rcases choice.2 with a|a
      · obtain ⟨j,p⟩ := B.one_color low a
        exact ⟨j,.inl p⟩
      obtain ⟨j,p⟩ := B.one_color low a
      exact ⟨j,.inr p⟩
    rw [purpose,choice.1]
    simp [Bands.select,choice.2]
  left
  simp [purpose,Bands.select,show sel ≠ 4 by omega,show sel ≠ 3 by omega,choice]

namespace ExactSearch

variable {B} (O : B.ExactSearch ε time driver)

include O

theorem full (low : (B.view ε).initial.Refines D₁)
    (l : B.sense ε r) (s : B.sense ε w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (on : B.Mated r w)
    (left : ¬B.forced r w) (right : ¬B.forced w r) :
    FullSearch time D₁ driver.read (B.view ε).virtual r w := by
  intro sel le ban
  have ask := B.query_ordinary low l s same pos on left right le ban
  refine ⟨B.purpose r w sel,?_,O.run _ _ _ _ _ ask⟩
  exact (B.request_target (sel := sel) (r := r) (w := w) low).imp_right
    (fun z => z.resolve_right (by omega))

theorem basic (low : (B.view ε).initial.Refines D₁)
    (l : B.sense ε r) (s : B.sense ε w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (f : B.forced r w) :
    BasicSearch time D₁ driver.read (B.view ε).virtual r w := by
  refine ⟨f,B.one_color low (B.forced_latched f),?_,?_⟩
  · exact Posts.witness (i := r) (j := w) (sel := 1) (A := (B.view ε).virtual)
      (O.run _ _ _ _ _ (B.query_first low l s same pos f))
  intro a _ nz
  exact Posts.witness (i := r) (j := w) (sel := 0) (A := (B.view ε).virtual)
    (O.run _ _ _ _ _ (B.query_outside low l s same pos f nz))

theorem compared (low : (B.view ε).initial.Refines D₁)
    (reach : (B.view ε).virtual.Reach r w) (req : D₁.Request r w) (pos : 0 < h.rank r) :
    Posts.Classified time D₁ driver (B.view ε).virtual r w := by
  have l := B.kept_at low req.1
  have s := B.kept_at low req.2.1
  have same : h.rank r = h.rank w := reach.level
  intro y ok
  refine ⟨_,O.mode r w l s same pos y ok,?_⟩
  by_cases a : B.forced r w
  · rw [show B.verdict r w = (true,false) by simp [verdict,Bands.classify,a]]
    exact O.basic low l s same pos a
  by_cases b : B.forced w r
  · rw [show B.verdict r w = (true,true) by simp [verdict,Bands.classify,a,b]]
    exact O.basic low s l same.symm (same ▸ pos) b
  rw [show B.verdict r w = (false,false) by simp [verdict,Bands.classify,a,b]]
  exact O.full low l s same pos (B.mated reach) a b

theorem supports (levels : π.level = h.rank) (start : time.base = (B.view ε).initial) :
    Dispatch.Supports (π.service driver) (B.view ε).virtual (time.catalog driver) := by
  apply Posts.Date.supports _ _ _ levels
  intro u ok _ r w reach req pos
  rw [start] at ok
  exact O.compared ok reach req pos

end ExactSearch

end Bag
end GMP.Panels.FrozenChart
