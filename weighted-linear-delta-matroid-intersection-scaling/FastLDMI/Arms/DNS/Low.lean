import FastLDMI.Arms.DNS.Earliest
import FastLDMI.Arms.DNS.Forced
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Low-degree implication rules -/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable [DecidableEq K]


def low (h : V → V) (B : Matrix V V K) (s : Finset V) (root : V → Bool)
    (F : V → Stamp V) (k a : ℕ) : Gauge V where
  space := s
  accept := LowSide h B s root F
  eligible i := root i = false ∧ Chosen B F i
  cap := ceiling a
  cost := tariff k a

def lowSeed (B : Matrix V V K) (root : V → Bool) (F : V → Stamp V)
    (mate : V → V) (adj : V → List V) (i : V) (T : Seg V) : Pulse V :=
  ⟨(T,if root i then none else
     some (opening mate adj i ((F i).seen && decide (B i (F i).parent ≠ 0)))),
    steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.jump,.read,
      .jump,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write,.write,.write]⟩

theorem low_seed (g : Levels h B s root F) (z : Alt B) (u : Partners h s mate)
    (w : Whole h s) (t : Cached B s a adj)
    (d : ∀ i ∈ s, root i = false → degree B s i ≤ 3*a) (p : i ∈ s) (k : ℕ) :
    Attached h B (low h B s root F k a) [i] (lowSeed B root F mate adj i T).result.2 := by
  simp only [lowSeed]
  cases r : root i with
  | true =>
    intro j v y b c
    have e := b.2.1 j c
    rw [List.mem_singleton.mp v,r] at e
    contradiction
  | false =>
    have e : ((F i).seen && decide (B i (F i).parent ≠ 0)) = true ↔ Chosen B F i := by
      simp [Chosen]
    apply open_block (G := low h B s root F k a) (a := a) u w t p _ rfl (fun _ v => v.1.whole)
    · exact fun v => ⟨r,e.mp v⟩
    · exact fun _ => d i p r
    intro v y b c m
    have z := e.mpr (first_chosen g z b c m)
    rw [v] at z
    contradiction

def ratio (B : Matrix V V K) (F : V → Stamp V) (i j : V) :=
  B i (F j).parent / B j (F j).parent

def discardFee := steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,
  .read,.read,.write,.write,.write,.write,.write,.write]

def equalFee := steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,
  .read,.read,.read,.read,.read,.mul,.read,.mul,.add,.read,.jump,.read,.read,.read,.write,
  .write,.write,.write,.write,.write,.write]

def lowCompare (B : Matrix V V K) (F : V → Stamp V) (adj : V → List V)
    (a : ℕ) (i j : V) (T : Seg V) : Pulse V :=
  if (F j).depth < (F i).depth then
    ⟨(T,some ⟨some j,adj i⟩),discardFee⟩
  else if (F i).depth < (F j).depth then
    ⟨(T,some ⟨some i,adj j⟩),discardFee⟩
  else
    let y := T.collect B i j (ratio B F i j) (6*a+1)
    ⟨(y.result.1,some ⟨some j,y.result.2⟩),y.time+equalFee⟩

def lowOps (B : Matrix V V K) (root : V → Bool) (F : V → Stamp V)
    (mate : V → V) (adj : V → List V) (a : ℕ) : Operations V :=
  ⟨lowSeed B root F mate adj,lowCompare B F adj a⟩

theorem discarded (g : Levels h B s root F) (z : Alt B) (t : Cached B s a adj)
    (p : i ∈ s) (q : degree B s i ≤ 3*a)
    (e : (low h B s root F k a).eligible j)
    (u : (low h B s root F k a).forces i j) (w : (low h B s root F k a).forces j i)
    (v : (F j).depth < (F i).depth) :
    Bridge B (low h B s root F k a) [i,j] (some i) (some j) ⟨some j,adj i⟩ := by
  apply passive_bridge (a := a) t p _ q rfl e w
  intro y b m x
  have r := earliest g z b m x (u y b m) e.2.1
  exact (not_lt.mpr r) v

theorem low_equal (g : Levels h B s root F) (z : Alt B)
    (p : degree B s i ≤ 3*a) (q : degree B s j ≤ 3*a)
    (e : (low h B s root F k a).eligible j)
    (u : (low h B s root F k a).forces i j) (w : (low h B s root F k a).forces j i)
    (v : (F i).depth = (F j).depth)
    (f : Sample (diff B s i j (ratio B F i j)) (6*a+1) l) :
    Bridge B (low h B s root F k a) [i,j] (some i) (some j) ⟨some j,l⟩ := by
  have y : Agrees B (low h B s root F k a) i j (ratio B F i j) :=
    fun t b m => fixed_ratio g z b m (u t b m) e.2 v
  have m := f.bound.trans (diff_bound _ _ _ _ _)
  exact y.bridge e w (f.exact_of_lt (by omega)) (show l.length ≤ 6*a+2 by omega)

theorem low_compare (g : Levels h B s root F) (z : Alt B) (t : Cached B s a adj)
    (d : ∀ i ∈ s, root i = false → degree B s i ≤ 3*a)
    (b : Index B xs k s T) (p : i ∈ s) (q : j ∈ s)
    (f : (low h B s root F k a).eligible i) (e : (low h B s root F k a).eligible j)
    (u : (low h B s root F k a).forces i j) (w : (low h B s root F k a).forces j i) :
    Paid B (low h B s root F k a) xs k T (tariff k a) (lowCompare B F adj a i j T) ∧
    Matched B (low h B s root F k a) [i,j] (some i) (some j)
      (lowCompare B F adj a i j T).result.2 := by
  have y := d i p f.1
  have a' := d j q e.1
  have r : discardFee ≤ tariff k a := by
    rw [show discardFee = 18 by rfl]
    unfold tariff; ring_nf; omega
  unfold lowCompare
  split
  next v =>
    exact ⟨⟨b,by dsimp only;omega⟩,discarded g z t p y e u w v⟩
  split
  next v =>
    exact ⟨⟨b,by dsimp only;omega⟩,(discarded g z t q a' f w u v).swap⟩
  have l := b.collect p q (ratio B F i j) (6*a+1)
  refine ⟨⟨l.index,?_⟩,low_equal g z y a' e u w (by omega) l.sample⟩
  have v := l.cost
  have t : expense k (6*a+1)+equalFee ≤ tariff k a := by
    rw [show equalFee = 32 by rfl]
    unfold expense tariff;ring_nf;omega
  dsimp only
  omega

theorem low_supplies (xs : List V) (k : ℕ) (g : Levels h B s root F) (z : Alt B)
    (u : Partners h s mate) (w : Whole h s) (t : Cached B s a adj)
    (d : ∀ i ∈ s, root i = false → degree B s i ≤ 3*a) :
    Supplies h B (low h B s root F k a) xs k (lowOps B root F mate adj a) := by
  refine ⟨fun _ v => v.1.proper,?_,?_⟩
  · intro T m i p
    refine ⟨⟨m,?_⟩,low_seed g z u w t d p k⟩
    simp only [lowOps,lowSeed,steps,List.length_cons,List.length_nil,low,tariff]
    ring_nf;omega
  exact fun _ m _ p _ q f e y r => low_compare g z t d m p q f e y r

end FastLDMI.Arms.DNS
