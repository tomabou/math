import Rank2.Prime.CompareMove

/-! A detected coefficient on the inactive side yields a new edge, whose persistence under the inverse motion is impossible. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
namespace Numeric
open Rank2.Internal.Cut (src snk)
open Bridge
variable {y z : K} {T : Mid m K}

def Unseen (W : Cells m K) (i j k : Fin m) :=
  Far W i j ∧ Edge W i k ∧ Edge W j k ∧ ¬Locked W i j ∧
  (first W i j k ≠ 0 ∨ third W i j k ≠ 0)

theorem first_linear (h : Standard W) (hn : Far W i j) (k : Fin m) :
    Pulse.linear W i j k = first W i j k := by
  rw [Pulse.linear,first,hn.2,h.swap j k]
  ring

theorem second_quad (h : Standard W) (hn : Far W i j) (e : Edge W i k) (f : Edge W j k) :
    second W i j k k = Pulse.quad W i j k + P W k k * first W i j k := by
  simp only [second,Pulse.quad,path_eq,first,det_eq,h.diag k,h.zeroQ k,h.same k,hn.2,
    h.swap i k,h.swap j k,h.reverse (h.back e),h.reverse e,h.reverse f,h.reverse (h.back f),
    h.opposite e,h.opposite f]
  ring

theorem Unseen.bad (hu : Unseen W i j k) (h : Standard W) :
    ¬(Pulse.linear W i j k = 0 ∧ Pulse.quad W i j k = 0) := by
  obtain ⟨hn,e,f,-,hb⟩ := hu
  rintro ⟨ha,hb'⟩
  rw [first_linear h hn] at ha
  have hh : second W i j k k = 0 := by rw [second_quad h hn e f,hb',ha,mul_zero,add_zero]
  exact hb.elim (fun u => u ha) (fun u => u (eq_three h hn.2 e (h.back f) ha hh))

theorem Unseen.half (hu : Unseen W i j k) (hw : Standard W) (ht : Full W ∨ Half W) :
    Half W ∧ ¬Positive W i ∧ ¬Positive W j ∧ Positive W k := by
  obtain ⟨hn,e,f,hd,-⟩ := hu
  rw [hw.locked_iff] at hd
  rcases ht with hf|hs
  · exact (hd (.inl (hf hn))).elim
  have hi : ¬Positive W i := fun h => hd (.inl (hs.on hn h))
  exact ⟨hs,hi,fun h => hd (.inr (hs.on (hw.sym hn) h)),hs.alt e hi⟩

theorem full_of_pattern (hw : Standard W) (hg : Naji.Prime (Edge W)) (ht : Half W)
    (hz : Standard Z) (hi : Pulse.Includes W Z) (hp : Pattern Z)
    (e : Edge Z i j) (hn : Far W i j) : Full Z := by
  obtain ⟨u,v,hv⟩ := Pulse.half_positive hg ht
  have hgz := hi.prime ht hw hz hg
  rcases hp.split Naji.homogeneous hz hgz with hb|hf|⟨r,hr⟩
  · exact (hi.gap hv (hb u v)).elim
  · exact hf
  have hs := hr.half hz (Pulse.no_center hgz hr.separated)
  rw [hi.same hg ht hs hw hz] at e
  exact (e hn.2).elim

theorem preserved_far (hw : Standard W) (hz : Standard Z) (hi : Pulse.Includes W Z)
    (ht : Half W) (hn : Far W i j) (h : Positive W i ∨ Positive W j) : Far Z i j := by
  refine ⟨hn.1,?_⟩
  by_contra e
  exact (hi.trim ht hw hz i j).mpr ⟨e,h⟩ hn.2


theorem Unseen.triangle (hu : Unseen W i j k) (hw : Standard W)
    (ht : Full W ∨ Half W) (h : Good W k y) (hz : Standard (shift W k y))
    (hn : Far W k l) (e : Edge (shift W k y) i j) :
    Triangle (shift W k y) i j k l ∧ ¬Pulse.Id (shift W k y) i j k l := by
  obtain ⟨hs,-,-,hk⟩ := hu.half hw ht
  have hv := preserved_far hw hz h.kept hs hn (.inl hk)
  obtain ⟨ha,a,b,-,-⟩ := hu
  have a' := h.kept.edge a
  have b' := h.kept.edge b
  refine ⟨⟨a',b',e,hv⟩,?_⟩
  intro he
  obtain ⟨z,w,hm⟩ := Numeric.reverse hw h.safe hz
  exact hm.product hz hv.2 (he.value hz a' b' z) e ha.2

def linearPair (W : Cells m K) (k i j : Fin m) : K :=
  P W i k + R W k i - (P W j k + R W k j)

def quadPair (W : Cells m K) (k i j : Fin m) : K :=
  P W i k * R W k i - P W j k * R W k j

def linearTri (W : Cells m K) (i j k l : Fin m) : K :=
  Pulse.linear W i j k - H W i j * (P W l k + R W k l)

def quadTri (W : Cells m K) (i j k l : Fin m) : K :=
  Pulse.quad W i j k - H W i j * (P W l k * R W k l)

def Detect (y a b : K) := y*a + y^2*b ≠ 0

theorem badPair (h : ¬atPair W k i j) : ¬(linearPair W k i j = 0 ∧ quadPair W k i j = 0) :=
  fun ⟨ha,hb⟩ => h ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩

theorem badTri (h : ¬Pulse.Id W i j k l) : ¬(linearTri W i j k l = 0 ∧ quadTri W i j k l = 0) :=
  fun ⟨ha,hb⟩ => h ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩

theorem Good.pair (h : Good W k y) (hw : Rich W) (hz : Rich (shift W k y))
    (hn : Far W k i) (hn' : Far W k j)
    (hd : Detect y (linearPair W k i j) (quadPair W k i j)) : False := by
  have ht := h.equal hw hz hn hn'
  rw [Pulse.A,Pulse.A,Pulse.B,Pulse.B] at ht
  apply hd
  unfold linearPair quadPair
  linear_combination ht

theorem Good.tri {a b : Fin m} (h : Good W k y) (hw : Rich W) (hz : Rich (shift W k y))
    (ht : Triangle W i j k l) (hf : Fork W k a b)
    (hd : Detect y (linearTri W i j k l) (quadTri W i j k l))
    (hm : Mute W s) (ha : s a = true) (hb : s b = true) (hk : s k = true) : False := by
  have he := h.pulse hw hz ht hf hm ha hb hk
  rw [Pulse.inner hw.standard ht.left ht.right,Pulse.A,Pulse.B] at he
  apply hd
  unfold linearTri quadTri
  linear_combination he

theorem Good.newEdge (h : Good W k y) (hw : Standard W) (hu : Unseen W i j k)
    (hd : Detect y (Pulse.linear W i j k) (Pulse.quad W i j k)) :
    Edge (shift W k y) i j := by
  rw [Edge,value hw h.safe,Pulse.inner hw hu.2.1 hu.2.2.1,hu.1.2,zero_add]
  exact hd

end Numeric

end Rank2.Prime
