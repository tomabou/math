import Rank2.Forest.Window
import Rank2.Forest.ReplaceRows
import Rank2.Merge.Rebase

/-!
# Direct strip lookups, lazy base lookups

Only the two strips and a center must be directly available. Arbitrary
entries retain their own cost and intermediate height budget.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Bundle Palette Code Run

structure Desk (A : Wire) (m : ℕ) (J T : Type) (s : ℕ) where
  center : Code A (Point m)
  base : Key m J T → Code A Scalar
  west : Bank A (Line m) (Line s)
  east : Bank A (Line s) (East m J)

variable {A B : Wire} {m s t w h H v b n : ℕ} {J T K : Type} [Field K] [DecidableEq K]
    {P : Palette m J T K} {σ : Fin s → Fin m} {g : Gauge K} {a : A K}
    {x : Fin m → K} {q : Desk A m J T s}

structure Open (g : Gauge K) (q : Desk A m J T s) (a : A K)
    (P : Palette m J T K) (x : Fin m → K) (σ : Fin s → Fin m) (w h H : ℕ) : Prop where
  center : Cost g q.center a x 0 h
  base : ∀ i, Gives g (q.base i) a (P.read i) w H
  west : Delivers g q.west a (P.leftStrip σ) 4 h
  east : Delivers g q.east a (P.rightStrip σ) 4 h

def Desk.restrict (q : Desk A m J T s) (τ : Fin t → Fin s) : Desk A m J T t :=
  ⟨q.center,q.base,fun i j => q.west i (atLine τ j),fun i => q.east (atLine τ i)⟩

def Desk.pull (q : Desk A m J T s) (p : Code B A) : Desk B m J T s :=
  ⟨.seq p q.center,fun i => .seq p (q.base i),Bank.pull p q.west,Bank.pull p q.east⟩

def Desk.core (q : Desk A m J T s) (σ : Fin s → Fin m) : Bank A (Line s) (Line s) :=
  fun i => q.west (atLine σ i)

def Desk.access (q : Desk A m J T s) (σ : Fin s → Fin m) : Access A (Key m J T) s where
  center := fun i => .atIdx q.center (σ i)
  core := q.core σ
  base := q.base
  left := fun k j => match k with
    | .core i _ | .terminal i _ => q.west i j
    | .frozen _ => .lit false
  right := fun i k => match k with
    | .core _ j => q.east i (.inl j)
    | .terminal _ j => q.east i (.inr j)
    | .frozen _ => .lit false

theorem Open.restrict (hq : Open g q a P x σ w h H) (τ : Fin t → Fin s) :
    Open g (q.restrict τ) a P x (σ ∘ τ) w h H :=
  ⟨hq.center,hq.base,hq.west.rows id (atLine τ),hq.east.rows (atLine τ) id⟩

theorem Open.weaken (hq : Open g q a P x σ w h H) (hw : w ≤ v) (hh : h ≤ b)
    (hH : H ≤ n) : Open g q a P x σ v b n :=
  ⟨hq.center.weaken le_rfl hh,fun i => (hq.base i).weaken hw hH,
    hq.west.weaken le_rfl hh,hq.east.weaken le_rfl hh⟩

theorem Open.pull (hq : Open g q a P x σ w h H) {p : Code B A} {y : B K}
    (hp : Meets (p.run (height g) y) a 0 0) :
    Open g (q.pull p) y P x σ w h H :=
  ⟨⟨(seq_meets hp hq.center.run).weaken le_rfl (by omega),hq.center.low⟩,
    fun i => (Gives.seq hp (hq.base i)).weaken (by omega) (by omega),
    (hq.west.pull hp).weaken le_rfl (by omega),(hq.east.pull hp).weaken le_rfl (by omega)⟩

theorem Open.before (hq : Open g q a P x σ w h H) (y : B K) :
    Open g (q.pull .fst) (a,y) P x σ w h H :=
  hq.pull ⟨rfl,le_rfl,le_rfl⟩

theorem Open.core (hq : Open g q a P x σ w h H) :
    Delivers g (q.core σ) a (subB σ P.C) 4 h := hq.west.rows (atLine σ) id

theorem Open.ready (hq : Open g q a P x σ w h H) (hh : 2 ≤ h) :
    Ready g (q.access σ) a (P.openAt x σ) w (max h H) := by
  refine ⟨?_,hq.core.weaken (by decide) (le_max_left ..),
    fun i => (hq.base i).weaken le_rfl (le_max_right ..),?_,?_⟩
  · intro i
    have h := hq.center.get (σ i)
    exact ⟨h.run.weaken (by decide) (le_max_left ..),Nat.le_trans h.low (le_max_left ..)⟩
  · rintro (⟨i,j⟩|⟨i,j⟩|t) k
    · exact (hq.west i k).weaken (by decide) (le_max_left ..)
    · exact (hq.west i k).weaken (by decide) (le_max_left ..)
    · exact (Gives.zero g a).weaken (by decide) (hh.trans (le_max_left ..))
  · rintro i (⟨j,k⟩|⟨j,k⟩|t)
    · exact (hq.east i (.inl k)).weaken (by decide) (le_max_left ..)
    · exact (hq.east i (.inr k)).weaken (by decide) (le_max_left ..)
    · exact (Gives.zero g a).weaken (by decide) (hh.trans (le_max_left ..))

def Desk.masked (q : Desk A m J T s) (σ : Fin s ↪ Fin m)
    (y : Code A (Point s)) : Code A (Point m) :=
  ReplaceRows.replace σ q.center fun i => .atIdx y i

theorem Open.masked (hq : Open g q a P x σ w h H) (e : Fin s ↪ Fin m)
    {f : Code A (Point s)} {y : Fin s → K} (hf : Cost g f a y 0 h) :
    Cost g (q.masked e f) a (patch x e y) (m*4) h := by
  have hs : s ≤ m := by simpa using Fintype.card_le_of_injective _ e.injective
  refine ⟨(ReplaceRows.replaced (e:=e) (q:=fun i => .atIdx f i) (w:=2)
    hq.center.run ?_ (fun _ hu => patch_off hu)).weaken
    (Nat.mul_le_mul_right _ hs) le_rfl,?_⟩
  · intro i
    rw [patch_site]
    exact (hf.get _).run
  intro i
  change height g (patch x e y i) ≤ h
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [patch_site]
    exact hf.low j
  rw [patch_off hi]
  exact hq.center.low i

end Rank2.Forest.Circuit
