import Rank2.Forest.Depot

/-!
# The charged comparison between the initial and current endpoints
Only the strips on the current support are materialized here.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code

structure Tariff (m s : ℕ) (L : Capacity) (cost : ℕ → ℕ) (w : ℕ) : Prop where
  size : ∀ t, t ≤ m → t ≤ 3*s → t ≤ L.size
  length : 3072*m ≤ L.length
  desk : ∀ t, t ≤ L.size → cost t ≤ w
  rate : (s+1)*L.rate ≤ w
  scan : detectW L.limit m ≤ w
  merge : L.full ≤ w

variable {A B : Wire} {m n s w d h : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K} {p : Code A (Point m)}
    {x y : Fin m → K} {L : Capacity} {cost : ℕ → ℕ}
    {P Q : Palette m J T K} {q : Depot A m J T} {E : Engine d m J}
    {D : Deck m H} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))}

theorem reference {b : B K} {u : Code B A} (hp : Cost g p a x 0 h)
    (hu : Meets (u.run (height g) b) a 0 0) : Cost g (.seq u p) b x 0 h :=
  ⟨(seq_meets hu hp.run).weaken le_rfl (by omega),hp.low⟩

theorem refBefore (hp : Cost g p a x 0 h) (b : B K) :
    Cost g (.seq .fst p) (a,b) x 0 h := reference hp ⟨rfl,le_rfl,le_rfl⟩

theorem Tariff.support (ht : Tariff m s L cost w) (hu : Legal F W D s) :
    count D.scope ≤ L.size :=
  ht.size _ (Charge.count_le _) (by have := hu.width; omega)

theorem Tariff.units (ht : Tariff m s L cost w) : 17*m ≤ w :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos (checkW L.limit))).trans ht.scan

theorem Tariff.minimal (ht : Tariff m s L cost w) (hL : Limits L h) : 17 ≤ w :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos (checkW L.limit))).trans
    (hL.detect.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans ht.rate))

variable [Fintype H] [Fintype J]

def survey (F : Atlas m H) (c : J) (E : Engine d m J)
    (q : Depot A m J T) (D : Deck m H) (p : Code A (Point m)) :
    Select A (Sheet m H) :=
  let r := q.openAt D.scope
  .keep (q.showAt D.scope)
    (.keep (r.slide (points D.scope) (.seq .fst p) (E.jump _))
      ((scan F D.scope c (r.pull .fst).base r.landed.base).bind fun f =>
        .send f (.seq .fst .fst)))

theorem surveyed (hE : Rated E L) (hL : Limits L h) (ht : Tariff m s L cost w)
    (hq : Stock g L (n+1) q a P x cost)
    (hp : Cost g p a y 0 L.height) (hv : Preserve F c P l)
    (hu : Current F c g h z P x W l s D y) (ha : Aligned P x Q y) :
    Selects g (survey F c E q D p) a (Logged F D.scope c P Q)
      (4*w) L.peak := by
  let u := strips P (points D.scope)
  let r := q.openAt D.scope
  have hr := hq.loaded D.scope
  have hi := ht.support hu.deck
  have hm := hu.offers (by have := hL.room; omega : h ≤ L.point)
  obtain ⟨j,hj,hw⟩ := hr.slide hE hi (refBefore hp u) hm.bounded ha hm.scope.range
  have hr' := hr.before (D := Landing m (count D.scope) J) j
  have hs := scanned hv.cover hv.start (hu.stand hv ha) hr'.supplies hw.supplies D.scope
  have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu.deck.width 1)).trans ht.rate
  have h₀ := (hq.ready.get D.scope).weaken (ht.desk _ hi) hE.height_le
  have hw' : 4*m+detectW L.limit m ≤ 2*w := by have := ht.units; have := ht.scan; omega
  unfold survey Selects
  refine (Arrives.keep (v := w+(2*w+0)) (b := L.peak) h₀ ?_).weaken (by omega) (by omega)
  refine (Arrives.keep (v := 2*w+0) (b := L.peak) (hj.weaken he le_rfl) ?_).weaken le_rfl
    (by omega)
  refine (Arrives.bind (v := 0) (b := 0) (hs.weaken hw' hL.detectH) ?_).weaken le_rfl
    (by omega)
  rintro f _ ⟨hf,rfl⟩
  exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨hf,rfl⟩

end Rank2.Forest.Retry
