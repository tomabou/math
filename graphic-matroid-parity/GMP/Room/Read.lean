import GMP.Room.Moves
import GMP.Recover
import GMP.Plugs.Uniform

/-!
# Interfacing the slot cache with the registry

The static workspace consists of the virtual store and the state
for preparing a face. The registry has its own potential and is
left intact while priming.
-/

namespace GMP.Room

open GMP.Cost GMP.Panels GMP.Panels.Commit GMP.Plugs

variable {S W : Type} (get : Plugs.Get W)

abbrev Static (W : Type) := Plugs.Store × Plugs.State W
abbrev Workspace (W S : Type) := Static W × S
abbrev Contact (W S : Type) := Routine Bit (Workspace W S × Commit.Cell) (Workspace W S × Bit)

def kept (v : Plugs.Source W) (U : Plugs.Store) (t : Static W) := t.1 = U ∧ t.2.1 = v

def prime (z : Workspace W S × Face Spot) : Run (Workspace W S) :=
  let p := frame (three get) ((z.1.1.1,z.1.2),z.1.1.2,z.2)
  (((p.1.1.1,p.1.2),p.1.1.2),p.2)

theorem prime_checked : Checked Bit (prime (S := S) get) := by
  certify_cost [three_checked get]

def phased (a : Contact W S) : Staged (Workspace W S) :=
  ⟨oriented a,prime get,prime_checked get⟩

def grid (x : Workspace W S) : Directory := x.1.2.1.1.2.2

theorem grid_view : View Bit (grid (W := W) (S := S)) := by
  unfold grid
  certify_cost

def reader (a : Contact W S) : Staged (Workspace W S) :=
  equipped grid_view (phased get a)

def lift (P : Static W → Prop) (F : Funds S) : Funds (Workspace W S) :=
  ⟨fun s => P s.1 ∧ F.valid s.2,fun s => F.credit s.2,F.price⟩

end GMP.Room

/-!
# The cache invariant is local to one scan
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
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

variable {U : Plugs.Store} {f : Commit.Face (Flag n m)}
  {V : Type} {A : Room.Contact W V} {F : Commit.Funds V} {X₀ : Plugs.Source W}

attribute [local irreducible] pack Plugs.three

def hot (v : Plugs.Source W) (U : Plugs.Store) (f : Commit.Face (Flag n m)) (s : Room.Static W) :=
  Room.kept v U s ∧ h.Cached f s.2.2

theorem preload (ready : h.Prepared get X₀ c)
    (le : c ≤ F.price) (A : Room.Contact W V) (U : Plugs.Store)
    (f : Commit.Face (Flag n m)) :
    Primed (Room.phased get A) (Room.lift (Room.kept X₀ U) F) (Room.lift (h.hot X₀ U f) F) (k+1) f := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨⟨x,src,r⟩,s⟩ ⟨⟨rfl,rfl⟩,good⟩
    obtain ⟨same,set,pay⟩ := ready f r
    refine ⟨⟨⟨⟨rfl,same⟩,set⟩,good⟩,?_⟩
    exact (Nat.add_le_add_right (pay.trans (Nat.mul_le_mul_right (k+1) le)) (F.credit s)).trans_eq
      (add_comm _ _)
  exact fun _ good => ⟨⟨good.1.1,good.2⟩,le_rfl⟩

theorem static_grid {s : Room.Workspace W V}
    (good : (Room.lift (Room.kept (h.stems L R P w₀) U) F).valid s) :
    Room.grid s = (L,h.pack.1.1) := by
  unfold Room.grid
  rw [good.1.2]
  rfl

end GMP.Panels.FrozenChart

/-!
# The individual numerical test under a concrete workspace

It suffices to return one entry at its true neighboring ranks.
The position tables may only be read. The separate numerical
structure may change its representation and its credit.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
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

variable {U : Plugs.Store} {f : Commit.Face (Flag n m)}
  {V : Type} {A : Room.Contact W V} {F : Commit.Funds V} {X₀ : Plugs.Source W}

attribute [local irreducible] pack Plugs.three

namespace Scene

variable {h} (D : h.Scene)

def ReadsAt (A : Room.Contact W V) (F : Commit.Funds V)
    (v : Plugs.Source W) (U : Plugs.Store) : Prop :=
  ∀ d < k+1, ∀ i j : Flag n m,
    D.on i.2 → h.rank i.2 = d+1 → D.on j.2 → h.rank j.2 = d →
    ∀ f : Commit.Face (Flag n m), Preloaded f i → Preloaded f j →
    ∀ r, h.Cached f r → ∀ s, F.valid s →
    let z := A.run (((U,v,r),s),d,address i,address j)
    z.1.1.1 = (U,v,r) ∧ Charge F s z.1.1.2 z.2 F.price ∧
      z.1.2 = D.A (h.upperPort (h.namesAt.atFlag i)) (h.lowerPort (h.namesAt.atFlag j))

attribute [local irreducible] Room.phased

theorem adjacent_entry (oracle : D.ReadsAt A F X₀ U) (f : Commit.Face (Flag n m)) :
    D.Adjacent (oriented A) (Room.lift (h.hot X₀ U f) F) f := by
  intro d bound i j pi gi pj gj li lj
  rintro ⟨⟨s,v,r⟩,z⟩ ⟨⟨⟨e,b⟩,cache⟩,ok⟩
  change s = U at e
  change v = X₀ at b
  subst s v
  obtain ⟨same,paid,result⟩ := oracle d bound i j pi gi pj gj f li lj r cache z ok
  refine ⟨⟨?_,paid.cost⟩,?_⟩
  · refine ⟨?_,paid.valid⟩
    change h.hot X₀ U f (A.run (((U,X₀,r),z),d,address i,address j)).1.1.1
    rw [same]
    exact ⟨⟨rfl,rfl⟩,cache⟩
  apply result.trans
  symm
  change D.entry _ _ = _
  rw [entry,ite_eq_left]
  rw [address_row,address_row]
  exact ⟨pi,pj,by omega⟩

end Scene

end GMP.Panels.FrozenChart

/-!
# The charged realization reader
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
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

variable {U : Plugs.Store} {f : Commit.Face (Flag n m)}
  {V : Type} {A : Room.Contact W V} {F : Commit.Funds V} {X₀ : Plugs.Source W}

attribute [local irreducible] pack Plugs.three

namespace Scene

variable {h} (D : h.Scene)

theorem workspace_prior (ready : h.Prepared get X₀ c)
    (le : c ≤ F.price) (oracle : D.ReadsAt A F X₀ U) :
    D.Prior (Room.phased get A) (Room.lift (Room.kept X₀ U) F) := by
  intro d _ b x y z _ _ _ _ _ _
  exact ⟨_,h.preload ready le A U _,D.adjacent_entry oracle (d,b,x,y,z)⟩

theorem serviced (ready : h.Prepared get (h.stems L R P w₀) c)
    (le : c ≤ F.price) (oracle : D.ReadsAt A F (h.stems L R P w₀) U)
    (permission : D.Permission) (lib : Valid h L) (a₀ : ℕ)
    (rate : ∀ arg, (routeCode.run arg).2 ≤ a₀) :
    D.Service (Room.reader get A)
      (Room.lift (Room.kept (h.stems L R P w₀) U) (F.renew a₀)) :=
  D.prepared Room.grid_view (D.workspace_prior ready le oracle) permission lib
    (fun _ good => h.static_grid good) a₀ rate

end Scene

end GMP.Panels.FrozenChart
