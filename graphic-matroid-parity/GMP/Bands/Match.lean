import GMP.Bands.Rules

/-!
# Two registrations per row and their address range

A slot is allowed to carry two equal records. A null column test
can neither select such a row nor return a mismatched rectangle.
-/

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

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open GMP.Queries
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch HoldsRow ArrayOf)

def portNo (r : Row n m) := 2*h.rank r + (h.suspended r).toNat

theorem port_range (pos : 0 < k) (r : Row n m) : h.portNo r < 2*(2*k+1) := by
  have := h.rank_bound r
  unfold portNo
  cases h.suspended r <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem port_identifies :
    h.portNo r = 2*d+b.toNat ↔ h.rank r = d ∧ h.suspended r = b := by
  unfold portNo
  cases b <;> cases h.suspended r <;> simp <;> omega

variable {U : Type} {tab₀ : Classes.Table U}

def Arranged (tab : Classes.Table U) := ∀ i : Row n m, (tab i.val).1 = h.portNo i

namespace Bag

variable {h} {B : h.Bag} {ban : Classes.Ban} {sel : ℕ} {q : Dispatch.Request}

open Dispatch (lookup keys exclude)

noncomputable def inquiry (B : h.Bag) (ε : Bool) (r w : Row n m) (sel : ℕ) (ban : Classes.Ban) :
    Dispatch.Request := (keys (B.view ε).virtual r w,sel,ban)

noncomputable def wanted (B : h.Bag) (ε : Bool) (u : Front (Row n m))
    (r w : Row n m) (sel : ℕ) :=
  (lookup (B.view ε).virtual u r w).column (B.purpose r w sel)

namespace Inquiry
variable (msg : B.Inquiry ε D₁ r w sel ban)

include msg

theorem next_level (nz : B.wanted ε D₁ r w sel r₃ ≠ 0) :
    h.rank r = h.rank r₃+1 := by
  have l : ((B.view ε).virtual.A r r₃ ≠ 0) ∨ ((B.view ε).virtual.A w r₃ ≠ 0) := by
    by_contra bad
    obtain ⟨off,away⟩ := not_or.mp bad
    rw [wanted,Dispatch.Lookup.column] at nz
    simp [Dispatch.lookup,ite_apply,not_ne_iff.mp off,not_ne_iff.mp away] at nz
  exact l.elim (fun z => (B.view ε).virtual.adjacent _ _ z)
    (fun z => msg.same.trans ((B.view ε).virtual.adjacent _ _ z))

theorem location {u : U} (tab : h.Arranged tab₀)
    (hold : HoldsRow tab₀ (Posts.block (B.inquiry ε r w sel ban) b) r₃ u) :
    h.rank r = h.rank r₃+1 ∧ h.suspended r₃ = b := by
  have id : h.portNo r₃ = 2*(h.rank r-1)+b.toNat := (tab r₃).symm.trans hold.1
  obtain ⟨lev,flag⟩ := h.port_identifies.mp id
  have := msg.high
  exact ⟨by omega,flag⟩

theorem indexed (tab : h.Arranged tab₀) (nz : B.wanted ε D₁ r w sel r₃ ≠ 0) :
    ∃ u, HoldsRow tab₀ (Posts.block (B.inquiry ε r w sel ban) (h.suspended r₃)) r₃ u := by
  have adj := msg.next_level nz
  refine ⟨_,?_,.inl rfl⟩
  apply (tab _).trans
  apply h.port_identifies.mpr
  exact ⟨by change h.rank r₃ = h.rank r-1; omega,rfl⟩

end Inquiry
end Bag
end GMP.Panels.FrozenChart

/-!
# From the two registrations to a complete inspection

For an exact search, both registrations must evaluate to the
same bit on the requested rows. The reply must also include
the original two scalar entries of that row.
-/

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

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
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
open GMP.Queries.Posts (Permitted CorrectAt Reads BasicSearch FullSearch HoldsRow ArrayOf)
open Dispatch (lookup keys exclude)

variable {ban : Classes.Ban} {sel : ℕ} {U Y : Type} {proc : Posts.System U Y}
  {π : Posts.Plan proc (numRows n m)} {time : Posts.Date π} {driver : Posts.Control proc}

variable {files : Y} {cards : ArrayOf U} {block : Bool}
  {probes : Posts.Marks U} {slot : U}

def PointsTo (ε : Bool) (D : Front (Row n m)) (r w : Row n m) (sel : ℕ)
    (ban : Classes.Ban) (tab : Classes.Table U) (probes : Posts.Marks U) :=
  ∀ b i, Permitted D ban i → ∀ u,
    HoldsRow tab (Posts.block (B.inquiry ε r w sel ban) b) i u →
      probes b u = B.wanted ε D r w sel i

def LocalHit (ε : Bool) (drv : Posts.Control proc) (r w : Row n m) (sel : ℕ)
    (ban : Classes.Ban) (files : Y) (slot : U) (i : Row n m) (c : ℕ) :=
  let A := (B.view ε).virtual.A
  ∃ p q, Reads drv.read files (B.inquiry ε r w sel ban,slot)
    (i.val,(A r i,A w i),p,q) c

structure Registered (ε : Bool) (time : Posts.Date π) (driver : Posts.Control proc) : Prop where
  tags : ∀ a, time.labels a → h.Arranged (Classes.table π.r a)
  price : π.hunt+2 ≤ π.price
  inquiries : ∀ D r w sel ban, B.Inquiry ε D r w sel ban →
    ∀ y a, time.config y → time.labels a → ∃ p,
      Posts.Requests time D y a (B.inquiry ε r w sel ban) p ∧
      B.PointsTo ε D r w sel ban (Classes.table π.r a) p
  report : ∀ D r w sel ban, B.Inquiry ε D r w sel ban →
    ∀ y a, time.config y → time.labels a → ∀ b i, Permitted D ban i → ∀ u,
      HoldsRow (Classes.table π.r a) (Posts.block (B.inquiry ε r w sel ban) b) i u →
        ∃ c, B.LocalHit ε driver r w sel ban y u i c ∧ π.hunt+c+8 ≤ π.price
  route : ∀ r w, B.sense ε r → B.sense ε w → h.rank r = h.rank w → 0 < h.rank r →
    ∀ y, time.config y → Reads driver.pair y (keys (B.view ε).virtual r w)
      (B.verdict r w) π.price

theorem Registered.exact {B : h.Bag} (ready : B.Registered ε time driver) :
    B.ExactSearch ε time driver := by
  refine ⟨?_,ready.route⟩
  intro D r w sel ban msg
  refine ⟨ready.price,?_⟩
  intro y a env ok
  obtain ⟨p,ask,m⟩ := ready.inquiries D r w sel ban msg y a env ok
  refine ⟨p,ask,?_,?_⟩
  · intro i valid nz
    obtain ⟨u,present⟩ := msg.indexed (ready.tags a ok) nz
    exact ⟨u,h.suspended i,present,fun e => nz ((m _ _ valid _ present).symm.trans e)⟩
  rintro i valid u ⟨b,present,found⟩
  obtain ⟨c,⟨p₁,p₂,seen⟩,bill⟩ := ready.report
    D r w sel ban msg y a env ok b i valid u present
  exact ⟨_,_,seen,rfl,⟨fun e => found ((m _ _ valid _ present).trans e),rfl⟩,bill⟩

theorem Registered.supports {B : h.Bag} (ready : B.Registered ε time driver)
    (levels : π.level = h.rank) (start : time.base = (B.view ε).initial) :
    Dispatch.Supports (π.service driver) (B.view ε).virtual (time.catalog driver) :=
  ready.exact.supports levels start

end Bag
end GMP.Panels.FrozenChart
