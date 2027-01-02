import NR53.RestitchHubs

/-! Relate the earlier pivot bit in the transcript to a wide child. Apply the preference rule only at equal price and a nonzero coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}
open Skew.Hubs Wedge.Replay
namespace Station
variable (e : Station x a tip root o α q P₀ f Q) (d : Setup x p tip root)
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)

section

include e d

theorem marked (k : Heads α root f) (h : k ∈ J) :
    favored x n k.val o ↔ (U).Broad k := by
  have m := e.center k h
  have z := (e.part _ m).flag _ m.2
  rw [and_iff_right rfl,← e.part_eq d (j:=j) (v:=v) (A:=A) k h] at z
  exact z.trans (IndexStack.wide_eq (R:=U) (k:=k))

theorem pick (h : i ∈ α.zone) (r : favored x n i o) :
    ∃ k ∈ J, (U).Broad k ∧ i = (U).hub k := by
  let k := (U).ofAxis i
  have t : k ∈ J := (e.mem d i).mpr h
  have g : i = k.val :=
    (((e.part _ (e.split.inside _ h)).flag i rfl).mp r).1.trans
      (e.owned d (j:=j) (v:=v) (A:=A) h).symm
  exact ⟨k,t,(e.marked d k t).mp (by rw [← g];exact r),g⟩

theorem favor (w : (Refill.tag x n).Known o α.zone π q s l j v B) (u : j ∈ α.zone)
    (k : Heads α root f) (h : k ∈ J) (wide : (U).Broad k)
    (only : ∀ t ∈ J, (U).Broad t → t = k)
    (r : (V).c ((U).hub k) ≠ 0) :
    ∃ k ∈ J, (U).Broad k ∧ j = (U).hub k := by
  have f₀ : q j = q k.val ∧ v k.val ≠ 0 := by
    change Spin.atPrice q j v k.val ≠ 0 at r
    simpa [Spin.atPrice] using r
  apply e.pick d u
  refine d.priority o w.valid j w.pin k.val ((w.area _).mpr h) ?_ ?_ ?_ ?_
  · exact (e.marked d (j:=j) (v:=v) (A:=A) k h).mpr wide
  · rw [(e.live h).price,(e.live u).price,f₀.1]
  · have y : x.vectors o k.val.val = v k.val :=
      (rectangle_in x.vectors w.valid k.val.isLt).symm.trans (congrFun w.row k.val)
    rw [y];exact f₀.2
  let t := (U).ofAxis j
  have a : t ∈ J := (e.mem d j).mpr u
  have b (l : Heads α root f) (y : l ∈ J) (z) (m : z ∈ Reader.part f l.val) :
      extent x n z o = {i | (U).ofAxis i = l}.ncard := by
    rw [e.part_eq d l y]
    exact (e.part _ (e.center l y)).mass _ m
  rw [b t a j (e.owned d (j:=j) (v:=v) (A:=A) u).symm,b k h k.val (e.center k h).2]
  by_cases r : (U).Broad t
  · rw [only t a r]
  have c : 2 < {i | (U).ofAxis i = k}.ncard :=
    (width_wide (show (U).hub k ∈ {i | (U).ofAxis i = k} from (U).own k)).mp
      (IndexStack.wide_eq.mpr wide)
  exact le_trans (not_lt.mp (fun p => r (IndexStack.wide_eq.mp
    ((width_wide (show (U).hub t ∈ {i | (U).ofAxis i = t} from (U).own t)).mpr p)))) c.le

theorem clean (h : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (m : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0) :
    (U).NoInside (V).B := by
  intro i k a
  have b : group α root f i = group α root f k := congrArg Subtype.val a
  have u : A.val (axis F i) (axis F k) = 0 := by
    by_cases r : i ∈ α.zone
    · have t : k ∈ α.zone := (e.same_zone d k).mp (b ▸ (e.same_zone d i).mpr r)
      rw [on r,on t] at b
      exact m _ _ ((e.split.same i r k t).mp b)
    rw [h _ r,LinearMap.zero_apply]
  change tightMatrix q A i k = 0
  simp [tightMatrix,u]

end

/-! The stored grading and the one positive-length realization recover a valid ordered row, without replaying the branch's previous search. -/
section

include e d

omit e d in
theorem lights (z : j ∈ α.zone) (allow : Allowed q s j v)
    (sm : ∀ i ∉ α.zone, v i = 0) (c : ∀ i ∈ α.zone, s i = σ i) :
    Allowed q σ j v := by
  intro i t
  have u := allow i t
  have w : i ∈ α.zone := by_contra fun r => t (sm _ r)
  exact ⟨u.1,(c _ z).symm.trans (u.2.trans (c _ w))⟩

omit e d in
theorem color (m : Wedge.Legal q σ A) :
    Graded (tightMatrix q A) (side M) Bool.not := by
  intro i k t
  have u : A.val (axis F i) (axis F k) ≠ 0 := fun u => t (by simp [tightMatrix,u])
  have b := (m i k u).2
  rw [painted,painted] at b
  cases r : side M i <;> cases y : side M k <;> simp [sign,r,y] at b ⊢

omit e d in
theorem tint (allow : Allowed q σ j v) :
    ∀ i, Spin.atPrice q j v i ≠ 0 → side M i = side M j := by
  intro i t
  have u : v i ≠ 0 := fun u => t (by simp [Spin.atPrice,u])
  have b := (allow i u).2
  rw [painted,painted] at b
  cases r : side M i <;> cases y : side M j <;> simp [sign,r,y] at b ⊢

set_option maxHeartbeats 1000000 in
theorem ordered (pos : 0 < l) (z : j ∈ α.zone) (h : v j = 1)
    (allow : Allowed q σ j v) (legal : Wedge.Legal q σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (sm : ∀ i ∉ α.zone, v i = 0)
    (w : (Refill.tag x n).Known o α.zone π q s l j v B)
    (real : Realizes (stretch q j l) σ (Spin.installed P₀ q A j v) (stars F j α.zone)) :
    Ordered U J j M := by
  have m : ∀ i, (U).ofAxis i ∈ J ↔ i ∈ α.zone := e.mem d
  refine ⟨⟨(m j).mpr z,?_,?_,?_,?_⟩,e.slim d,e.favor d w z,color legal,tint allow,e.clean d off cross⟩
  · change Spin.atPrice q j v j = _
    simp [Spin.atPrice,h]
  · intro i t
    change Spin.atPrice q j v i = _
    simp [Spin.atPrice,sm i (mt (m i).mpr t)]
  · intro i t k
    change tightMatrix q A i k = _
    simp [tightMatrix,off i (mt (m i).mpr t)]
  refine recover_span (R:=U) (S:=J) (P:=fun k => forget (Q k.val)) (e.stars_ok d)
    (odd _ _) legal allow rfl rfl (e.labels d (j:=j) (v:=v) (A:=A)) pos ?_
  rw [e.area d]
  exact real

end

end Station

end NR53.Branched.Restitch
