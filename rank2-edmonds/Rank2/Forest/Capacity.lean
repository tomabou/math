import Rank2.Forest.Slide
import Rank2.Forest.Anchor

/-!
# Resource bounds for moving strips and simultaneous chart merges
The larger amount available for one final merge pays for all old
conditions, including conditions on sites outside the displacement.
The local bound pays only for the current nodes of a balanced descent.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Merge Palette Run Component
open Secant (pairH pairW)

structure Engine (d m : ℕ) (J : Type) where
  jump : ∀ s, Tool m s J
  merge : ∀ s u, Merge.Pair d s 2 u 3

structure Capacity where
  size : ℕ
  length : ℕ
  rate : ℕ
  full : ℕ
  limit : ℕ
  extra : ℕ
  height : ℕ
  lazyMax : ℕ
  bump : ℕ
  peak : ℕ
  point : ℕ
  alpha : ℕ

def Capacity.tax (L : Capacity) (u : ℕ) := min ((u+1)*L.rate) L.full

def Capacity.reads (L : Capacity) (n : ℕ) := L.limit - n*L.extra

def Capacity.lazyH (L : Capacity) (n : ℕ) := L.lazyMax - n*L.bump

def Capacity.chartH (L : Capacity) := pairH L.lazyMax

variable {m d s u v w n : ℕ} {K J T : Type} [Fintype J] [Field K]
    {P Q : Palette m J T K} {g : Gauge K} {x y : Fin m → K}
    {L : Capacity} {E : Engine d m J}

structure Rated (E : Engine d m J) (L : Capacity) : Prop where
  positive : 7 ≤ L.height
  order : L.height ≤ L.lazyMax
  peak_le : L.chartH ≤ L.peak
  point_le : L.point ≤ L.height
  alpha_le : L.alpha ≤ L.point
  affordable : m + L.limit + 10 ≤ L.rate
  slide : ∀ s, s ≤ L.size → ∃ M N W F G, Works (E.jump s) M N W F G ∧
    slideW s M N W ≤ (s+1)*L.rate ∧ entryW N ≤ L.extra ∧
    jumpH M N F G L.height ≤ L.peak ∧ entryH M N F G L.height ≤ L.bump
  pair : ∀ s u, s ≤ L.size → s ≤ u → u ≤ L.length →
    ∃ t p, Merges (E.merge s u) t p ∧
      2*Access.work s u (pairW L.limit)+t ≤ L.tax u ∧
      L.chartH+p.eval (L.alpha+L.chartH+s+u) ≤ L.peak

structure Room (L : Capacity) (n : ℕ) : Prop where
  work : n*L.extra ≤ L.limit
  height : n*L.bump ≤ L.lazyMax

theorem Room.smaller (h : Room L n) (hn : v ≤ n) : Room L v :=
  ⟨(Nat.mul_le_mul_right _ hn).trans h.work,(Nat.mul_le_mul_right _ hn).trans h.height⟩

theorem Room.charge (h : Room L (n+1)) :
    L.reads (n+1)+L.extra ≤ L.reads n ∧ L.lazyH (n+1)+L.bump ≤ L.lazyH n := by
  have h₁ := h.work
  have h₂ := h.height
  simp only [Capacity.reads,Capacity.lazyH,Nat.succ_mul] at h₁ h₂ ⊢
  omega

theorem Rated.height_le (h : Rated E L) : L.height ≤ L.peak := by
  have hv := h.order
  refine le_trans ?_ h.peak_le
  unfold Capacity.chartH pairH
  omega

theorem Rated.alpha (h : Rated E L) : L.alpha ≤ L.height := h.alpha_le.trans h.point_le

theorem Rated.ready_height (h : Rated E L) : max L.height L.lazyMax ≤ L.chartH := by
  have hv := h.order
  unfold Capacity.chartH pairH
  omega

theorem Rated.atLeast (h : Rated E L) : 7 ≤ L.chartH :=
  h.positive.trans ((le_max_left _ _).trans h.ready_height)

variable [DecidableEq K] {A D : Wire} {a : A K} {q : Desk A m J T s}
    {σ : Fin s ↪ Fin m} {B U : Support m}

structure Loaded (g : Gauge K) (L : Capacity) (n : ℕ) (q : Desk A m J T s)
    (a : A K) (P : Palette m J T K) (x : Fin m → K) (σ : Fin s ↪ Fin m) : Prop where
  desk : Open g q a P x σ (L.reads n) L.height (L.lazyH n)
  cap : Ceiling P x g L.point L.height
  point : Stage.Bounded g L.point x
  room : Room L n

section
omit [Fintype J]

theorem Loaded.pull (hq : Loaded g L n q a P x σ) {p : Code D A} {y : D K}
    (hp : Meets (p.run (height g) y) a 0 0) :
    Loaded g L n (q.pull p) y P x σ :=
  ⟨hq.desk.pull hp,hq.cap,hq.point,hq.room⟩

theorem Loaded.before (hq : Loaded g L n q a P x σ) (y : D K) :
    Loaded g L n (q.pull .fst) (a,y) P x σ :=
  hq.pull ⟨rfl,le_rfl,le_rfl⟩

theorem Loaded.narrow {q : Desk A m J T (count B)}
    (hq : Loaded g L n q a P x (points B)) (he : Inside U B) :
    Loaded g L n (q.narrow he) a P x (points U) :=
  ⟨hq.desk.narrow he,hq.cap,hq.point,hq.room⟩

theorem Loaded.reduce (hq : Loaded g L n q a P x σ) (hv : v ≤ n) :
    Loaded g L v q a P x σ :=
  ⟨hq.desk.weaken (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hv) _) le_rfl
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hv) _),hq.cap,hq.point,hq.room.smaller hv⟩

theorem Loaded.opened (hq : Loaded g L n q a P x σ) :
    Open g q a P x σ L.limit L.height L.lazyMax :=
  hq.desk.weaken (Nat.sub_le ..) le_rfl (Nat.sub_le ..)

theorem Loaded.supplies (hq : Loaded g L n q a P x σ) :
    Supplies g q.base a P.read L.limit L.lazyMax := hq.opened.base

end

theorem Loaded.slide {f : Code A (Point m)}
    (hq : Loaded g L (n+1) q a P x σ) (hr : Rated E L) (hs : s ≤ L.size)
    (hf : Cost g f a y 0 L.height) (hy : Stage.Bounded g L.point y)
    (ha : Aligned P x Q y) (he : ∀ i, i ∉ Set.range σ → x i = y i) :
    ∃ z, Meets ((q.slide σ f (E.jump s)).run (height g) a) z ((s+1)*L.rate) L.peak ∧
      Loaded g L n q.landed (a,z) Q y σ := by
  obtain ⟨M,N,W,F,G,hp,hw,hn,hh,hv⟩ := hr.slide s hs
  obtain ⟨z,hz,ho⟩ := hq.desk.slide hf hp ha he (hq.cap.bound _ _ ha hy)
  have ht := hq.room.charge
  exact ⟨z,hz.weaken hw hh,ho.weaken ((Nat.add_le_add_left hn _).trans ht.1) le_rfl
    ((Nat.add_le_add_left hv _).trans ht.2),hq.cap.move ha,hy,hq.room.smaller (by omega)⟩

end Rank2.Forest.Circuit
