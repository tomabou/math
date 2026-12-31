import Rank2.Forest.AllowancePeak
import Rank2.Forest.Candidate

/-!
# Reconstructing rows and columns on demand
A depot stores accessor programs and a program for materializing two
strips. The cost of materialization is parameterized by the requested
number of sites. Applications use products with the lazy corrections.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Component Palette Code Run

abbrev Strips (m s : ℕ) (J : Type) : Wire :=
  Both (Mat (Line m) (Line s)) (Mat (Line s) (East m J))

structure Depot (A : Wire) (m : ℕ) (J T : Type) where
  center : Code A (Point m)
  base : Reader A (Key m J T)
  showAt : ∀ B : Support m, Code A (Strips m (count B) J)

variable {m s n w h : ℕ} {A D : Wire} {K J T : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {p : Palette m J T K} {x : Fin m → K}
    {σ : Fin s → Fin m} {B : Support m} {q : Depot A m J T}
    {L : Capacity} {cost : ℕ → ℕ}

def strips (p : Palette m J T K) (σ : Fin s → Fin m) : Strips m s J K :=
  (p.leftStrip σ,p.rightStrip σ)

structure Delayed (g : Gauge K) (q : Depot A m J T) (a : A K)
    (p : Palette m J T K) (x : Fin m → K) (w h : ℕ) (cost : ℕ → ℕ) : Prop where
  center : Cost g q.center a x 0 h
  base : Supplies g q.base a p.read w h
  measured : Measured p x g h
  get : ∀ B, Meets ((q.showAt B).run (height g) a) (strips p (points B)) (cost (count B)) h

def Depot.pull (q : Depot A m J T) (f : Code D A) : Depot D m J T :=
  ⟨.seq f q.center,fun k => .seq f (q.base k),fun B => .seq f (q.showAt B)⟩

theorem Delayed.pull (hq : Delayed g q a p x w h cost) {f : Code D A} {b : D K}
    (hf : Meets (f.run (height g) b) a 0 0) :
    Delayed g (q.pull f) b p x w h cost :=
  ⟨⟨(seq_meets hf hq.center.run).weaken (by omega) (by omega),hq.center.low⟩,
    fun i => (Gives.seq hf (hq.base i)).weaken (by omega) (by omega),hq.measured,
    fun B => (seq_meets hf (hq.get B)).weaken (by omega) (by omega)⟩

theorem Delayed.before (hq : Delayed g q a p x w h cost) (b : D K) :
    Delayed g (q.pull .fst) (a,b) p x w h cost :=
  hq.pull ⟨rfl,le_rfl,le_rfl⟩

structure Stock (g : Gauge K) (L : Capacity) (n : ℕ) (q : Depot A m J T) (a : A K)
    (p : Palette m J T K) (x : Fin m → K) (cost : ℕ → ℕ) : Prop where
  ready : Delayed g q a p x (L.reads n) L.height cost
  lower : L.height ≤ L.lazyH n
  cap : Ceiling p x g L.point L.height
  point : Stage.Bounded g L.point x
  room : Room L n

theorem Stock.pull (hq : Stock g L n q a p x cost) {f : Code D A} {b : D K}
    (hf : Meets (f.run (height g) b) a 0 0) :
    Stock g L n (q.pull f) b p x cost :=
  ⟨hq.ready.pull hf,hq.lower,hq.cap,hq.point,hq.room⟩

theorem Stock.before (hq : Stock g L n q a p x cost) (b : D K) :
    Stock g L n (q.pull .fst) (a,b) p x cost :=
  hq.pull ⟨rfl,le_rfl,le_rfl⟩

theorem Delayed.weaken (hq : Delayed g q a p x w h cost) {v b : ℕ}
    (hw : w ≤ v) (hh : h ≤ b) : Delayed g q a p x v b cost :=
  ⟨hq.center.weaken le_rfl hh,fun i => (hq.base i).weaken hw hh,
    ⟨hq.measured.center.mono hh,fun i j => (hq.measured.core i j).trans hh,
      fun i j => (hq.measured.right i j).trans hh⟩,fun B => (hq.get B).weaken le_rfl hh⟩

variable [Fintype J]

def Depot.openAt (q : Depot A m J T) (B : Support m) :
    Desk (Both A (Strips m (count B) J)) m J T (count B) where
  center := .seq .fst q.center
  base := fun k => .seq .fst (q.base k)
  west := Code.get (.seq .snd .fst)
  east := Code.get (.seq .snd .snd)

theorem Stock.loaded (hq : Stock g L n q a p x cost) (B : Support m) :
    Loaded g L n (q.openAt B) (a,strips p (points B)) p x (points B) := by
  have hb := hq.ready.before (D := Strips m (count B) J) (strips p (points B))
  refine ⟨⟨hb.center,fun i => (hb.base i).weaken le_rfl hq.lower,?_,?_⟩,
    hq.cap,hq.point,hq.room⟩
  · exact Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hb.measured.west _)
  · exact Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hb.measured.east _)

theorem Delayed.stock {b : Allowance} (hq : Delayed g q a p x b.read b.input cost)
    (hx : Stage.Bounded g b.small x) (hM : Fintype.card (East m J) ≤ b.M)
    (ε D : ℝ) (P Q : Polynomial ℕ) :
    Stock g (b.budget ε D P Q) b.fuel q a p x cost := by
  refine ⟨hq.weaken ?_ b.input_le,?_,Allowance.caps hM hq.measured,
    hx.mono (show b.small ≤ b.point by unfold Allowance.point; omega),Allowance.room ..⟩
  · rw [Allowance.reads]; omega
  · rw [Allowance.height_eq]; exact le_rfl

end Rank2.Forest.Circuit
