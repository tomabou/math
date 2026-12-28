import GMP.Time.Search.ForgeReady

/-!
# Booting both orientation calendars from the permanent arcs
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

abbrev Box (X : Type) := ℕ × Cart.Box X

def clock (lib : Desk.Library X) (z : Factory) : Run (Box X) :=
  let h := z.1.1.1
  Cost.bind (Cost.frame (Calendar.start lib)
    ((z.1.1.2.2.2,h,z.2.1),h.2.2.1.1,h.2,z.1.2,z.2.2)) fun v =>
  ret (v.1.1,v.1.2.1,1,v.1.2.2,v.2)

private theorem check_clock {Y : Type} {f : Calendar.Input → Run Y} (ok : Checked Bit f) :
    Checked Bit (fun z : Factory =>
      let h := z.1.1.1
      Cost.bind (Cost.frame f
        ((z.1.1.2.2.2,h,z.2.1),h.2.2.1.1,h.2,z.1.2,z.2.2)) fun v =>
      ret (v.1.1,v.1.2.1,(1:ℕ),v.1.2.2,v.2)) := by
  certify_cost

theorem clock_checked (lib : Desk.Library X) : Checked Bit (clock lib) :=
  check_clock (Calendar.start_checked lib)

attribute [local irreducible] Calendar.start

theorem clock_eq
    (eq : blueprint n m = (Coffer.header E,a.params,slots n,Radix.radix n))
    (h : E.a = a)
    (e : Calendar.start lib (Calendar.setup E kit kit P) = (V.data,c)) :
    clock lib (factory n m a kit Z P) =
      ((Radix.radix n,Cart.box E (vacant Z) V),c+1) := by
  have p : (Mirror.shape E).2.1.1 = E.pitch := rfl
  have s : (Coffer.header E).2 = Mirror.shape E := rfl
  simp only [Calendar.setup] at e
  simp only [clock,factory,eq,p,s,Cost.frame,Cost.bind,ret,e,Cart.box,Coffer.data,vacant,h,add_zero]

theorem clock_spec (lib : Desk.Library X) (w : Filled n m board a kit Z P i) :
    let E := Dials.config n m a
    ∃ V c, clock lib (factory n m a kit Z P) =
      ((Radix.radix n,Cart.box E (vacant Z) V),c+1) ∧
      Calendar.Boot lib E (vacant Z) V P c := by
  have t : 0 < slots n := lt_of_lt_of_le (by decide) (slots_lb n)
  have ok := w.kitOK
  rw [← w.size] at ok t
  obtain ⟨V,c,e,y⟩ := Calendar.start_spec lib w.good rfl rfl rfl w.empty.arcs ok ok t
    (Nat.succ_pos _)
  exact ⟨_,_,clock_eq w.header rfl e,y⟩

end GMP.Search.Forge

/-!
# Charged geometric and calendar setup from the actual HI core
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

def setup (lib : Desk.Library X) (q : Change.Core) : Run (Change.Core × Box X) :=
  Cost.bind (context q) fun z =>
  Cost.bind (Cost.frame found z) (Cost.frame (clock lib))

theorem setup_checked (lib : Desk.Library X) : Checked Bit (setup lib) :=
  Checked.pipe context_checked
    (.pipe (.frame found_checked) (.frame (clock_checked lib)))

attribute [local irreducible] context found clock

theorem setup_eq
    (eq : context q = ((q,blueprint n m,board),i))
    (f : found (blueprint n m,board) = (factory n m a kit Z P,j))
    (v : clock lib (factory n m a kit Z P) =
      ((Radix.radix n,Cart.box E (vacant Z) V),c+1)) :
    setup lib q = ((q,Radix.radix n,Cart.box E (vacant Z) V),i+(j+(c+1)+1)+1) := by
  simp only [setup,Cost.bind,Cost.frame,eq,f,v]

theorem setup_spec (lib : Desk.Library X) (size : Schedule.Compact n m)
    (hs : UMP.Independent G.matrix s)
    {t : Schedule.Body n m} {f : Schedule.Chart n m}
    (w : q.Ready G s t f) :
    ∃ E Z P V i d, setup lib q = ((q,Radix.radix n,Cart.box E (vacant Z) V),i) ∧
      Quire.Board E G s q.data.rows ∧ City.Empty E.a Z P ∧
      Calendar.Boot lib E (vacant Z) V P d ∧
      i+Purse.startFee lib E n m P+40 ≤ total lib n m + d := by
  obtain ⟨A,i,e,p,g⟩ := context_spec w
  obtain ⟨a,kit,Z,P,j,y,u⟩ := found_spec size.npos p m
  obtain ⟨V,c,b,v⟩ := clock_spec lib u
  have h := u.cap lib
  exact ⟨Dials.config n m a,Z,P,V,_,c,setup_eq e y b,u.quire hs w size.npos p,u.empty,v,
    by unfold total; omega⟩

end GMP.Search.Forge

/-!
# One checked initialization for the four clients
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

def seed (lib : Desk.Library X) (z : Change.Boot) : Run (Schedule.Station (Service.Store X)) :=
  Cost.bind (Cost.frame (setup lib) ((z.1,z.2.1),z.2.2)) fun v =>
  Cost.bind (Cost.frame (Origin.run lib)
    ((v.1.1,v.2.2.1),v.1.2,v.2.2.2.1,v.2.1,v.2.2.2.2)) fun t =>
  Cabin.seed (t.1.1,t.1.2,t.2.2.2.1,t.2.2.1,t.2.2.2.2)

private theorem seed_checker {U K A R B Y : Type}
    {a : K → Run (K × ℕ × A × B)}
    {b : R × A × K × B → Run (R × A × K × B)}
    {f : U × ℕ × K × A × B → Run Y}
    (h : Checked Bit a) (i : Checked Bit b) (j : Checked Bit f) :
    Checked Bit (fun z : U × R × K =>
      Cost.bind (Cost.frame a ((z.1,z.2.1),z.2.2)) fun v =>
      Cost.bind (Cost.frame b
        ((v.1.1,v.2.2.1),v.1.2,v.2.2.2.1,v.2.1,v.2.2.2.2)) fun t =>
      f (t.1.1,t.1.2,t.2.2.2.1,t.2.2.1,t.2.2.2.2)) := by
  certify_cost

theorem seed_checked (lib : Desk.Library X) : Checked Bit (seed lib) :=
  seed_checker (setup_checked lib) (Origin.checked lib)
    (Cabin.checked_seed (A:=GMP.Outer.Board) (B:=Cart.Box X) (K:=Change.Core))

def routine (lib : Desk.Library X) : Service.Seed X :=
  ⟨seed lib,seed_checked lib⟩

attribute [local irreducible] setup Origin.run Cabin.seed

theorem seed_eq {Y : Calendar.Clock X} {B : District.Book} {A : Roll.Data}
    (e : setup lib q = ((q,Radix.radix n,Cart.box E (vacant Z) V),i))
    (w : Origin.run lib (A,Bindery.desk E (vacant Z) V q) =
      ((A,Bindery.desk E B Y q),j)) (s : UMP.Selection m) (G : Instance (Fin n) (Fin m)) :
    (routine lib).run (GMP.Outer.board G s,A,q) =
      (Service.sat G s E 0 q B Y 0 0 (#[],0) (#[],0),i+(j+8+1)+1) := by
  simp only [Bindery.desk] at w
  simp only [Cart.box] at e
  simp only [routine,seed,Cost.bind,Cost.frame,e,w,Cabin.seed_eq,Service.sat,Cart.box]

end GMP.Search.Forge

/-!
# Opening a search on its actual preprocessed board
-/

namespace GMP.Search.Forge

open GMP.Cost GMP.Graphic GMP.Cluster Geometry Wire Dials

variable {n m d k h N K i j c r b x y z u v t : ℕ}
  {E : District.Config} {a : City.Station} {Z : City.State} {P : Wire.Batch}
  {s : UMP.Selection m} {G : Instance (Fin n) (Fin m)} {q : Change.Core}
  {R : Probe.Rows} {board : GMP.Cluster.Store}
  {kit kit' kit'' : Mini.Kit} {tab : Catalog.Table} {vectors : Vectors.Array2}

variable {X : Type} {lib : Desk.Library X} {V : Calendar.Clock X}

theorem run_spec (lib : Desk.Library X) (size : Schedule.Compact n m)
    (hs : UMP.Independent G.matrix s)
    (w : q.Ready G s (Ordered.Input.initial G.matrix s) Physical.unit) :
    let A := Tags.roots (Ordered.Input.config G.matrix s)
    let t := Ordered.Input.initial G.matrix s
    ∃ E B V c, (routine lib).run (GMP.Outer.board G s,A,q) =
      (Service.sat G s E 0 q B V 0 0 (#[],0) (#[],0),c) ∧
      Phase.Before lib E B V G s 0 t Physical.unit q ∧
      c+Purse.hold lib E B V t (Motions.toll n m) ≤ total lib n m := by
  obtain ⟨E,Z,P,V,i,d,e,h,u,v,b⟩ := setup_spec lib size hs w
  obtain ⟨B,Y,j,r,y,p⟩ := Phase.origin (B:=vacant Z) u v (fun _ => id) rfl h w
  exact ⟨E,B,Y,i+(j+8+1)+1,seed_eq e r s G,y,by omega⟩

def Priced (lib : Desk.Library X) (C : ℕ) :=
  ∀ {n m}, Schedule.Compact n m → total lib n m ≤ C*m*Time.width n

theorem works {C : ℕ} (p : Priced lib C) : Service.Works lib (routine lib) C := by
  intro n m size G s hs
  obtain ⟨same,roots,w,_⟩ := Change.boot_spec hs
  obtain ⟨E,B,V,c,e,b,d⟩ := run_spec lib size hs w
  refine ⟨E,B,V,c,?_,b,d.trans (p size)⟩
  conv_lhs at e =>
    arg 2
    arg 1
    rw [← same]
  rw [← roots] at e
  exact e

def methods (lib : Desk.Library X) := (Service.plant lib (routine lib)).methods

theorem correct {C : ℕ} (p : Priced lib C) (size : Schedule.Compact n m)
    (G : Instance (Fin n) (Fin m)) :
    Schedule.Correct (methods lib) n m G (Schedule.Plant.coefficient (C+1500000)) :=
  Service.correct (works p) size G

end GMP.Search.Forge

