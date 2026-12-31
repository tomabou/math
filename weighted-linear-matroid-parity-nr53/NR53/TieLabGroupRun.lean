import NR53.TieLabRecovery

/-! Reconstruction before a chain uses only the old contact block of each child. Replacing the other entries by their actual values does not affect this invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Branched Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {a : ℕ} {labels : Mem ℕ} {fees : Mem ℤ} {bks : Mem (Grid F)}
  {y : Refill.File F} {γ : Spin.Structure (Fin n)}
  {g : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
variable {Y : Type} {q : Fin n → Y} {L : ℕ} {c : Mem F}
variable {i j k : Fin n} {r₀ : Fin n → Y}

section

def AgreesOn (q : Fin n → Y) (K J : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, q i = q j → K i j = J i j

theorem AgreesOn.transport (v : AgreesOn q K J) (h : Internal q D) :
    AgreesOn q (Repair.transport D K) (Repair.transport D J) := by
  intro i j e
  apply sub_eq_zero.mp
  rw [← Matrix.sub_apply,← transport_sub]
  by_contra u
  obtain ⟨k,l,a,b,m⟩ := transport_trace u
  exact m (sub_eq_zero.mpr (v k l ((h i k a).symm.trans (e.trans (h j l b)))))

theorem AgreesOn.blocks (u : AgreesOn q K J) : onChildren q K = onChildren q J := by
  ext i j
  by_cases d : q i = q j
  · rw [onChildren_same d,onChildren_same d,u i j d]
  rw [onChildren_diff d,onChildren_diff d]

theorem block_id (u : Internal q K) : onChildren q K = K := by
  ext i j
  by_cases d : q i = q j
  · exact onChildren_same d
  rw [onChildren_diff d]
  exact (Classical.byContradiction (fun v => d (u i j v))).symm

theorem ChildrenAt.replace (e : ChildrenAt τ q a κ β K D M W π p P color) (b : AgreesOn q K J) :
    ChildrenAt τ q a κ β J D M W π p P color := by
  obtain ⟨R,y⟩ := e.book
  rw [(b.transport e.split).blocks] at y
  exact ⟨e.rows,e.toll,e.signs,e.sub,e.split,e.unit,e.price,e.sides,e.link,R,y⟩

structure Joining (q r₀ : Fin n → Y) (s : Fin n) (K : Matrix (Fin n) (Fin n) F)
    (f : V → Fin n → F) : Prop where
  merge : ∀ i j, q i = q j → r₀ i = r₀ j
  part : Internal r₀ K
  column : Confines r₀ s (center s f)

def afterTable (s : Fin n) (K : Matrix (Fin n) (Fin n) F) (f : V → Fin n → F) :=
  transport (changeAt s (summed f))⁻¹ K

namespace Joining
variable (v : Joining q r₀ s K f)
include v

theorem children (m : Internal q D) : Internal r₀ D := fun i j t => v.merge i j (m i j t)

theorem corrected (d : Fin n → ℤ) : Internal r₀ (adjusted s d K f) := by
  have b : Confines r₀ s (lateRow s d K) := by
    intro i a
    exact (v.part s i (by intro g;exact a (by simp [lateRow,g]))).symm
  intro i j t
  by_contra h
  have m (i j) (e : r₀ i ≠ r₀ j) : center s f i * lateRow s d K j = 0 := by
    by_contra r
    exact e ((v.column i (left_ne_zero_of_mul r)).trans (b j (right_ne_zero_of_mul r)).symm)
  have z : K i j = 0 := by by_contra a;exact h (v.part i j a)
  exact t (by rw [adjusted,Matrix.sub_apply,biv,Matrix.sub_apply,Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply,m i j h,mul_comm,m j i (Ne.symm h),z,sub_zero,sub_zero])

theorem after : Internal r₀ (afterTable s K f) :=
  internal_transport (internal_inverse (internal_change _ v.column)) v.part

end Joining

end

/-! The terminal scan of an enclosed invocation records a forest with no branch crossing a component boundary. -/
section

theorem Begun.grouped (b : Begun τ s P d K f color z W) (h : Joined s P d times color f K)
    (v : StableGroups q (conclude z)) :
    let κ := Collect.extract (Roll.layer (Uncut.thin (conclude z)))
    GroupedRows q κ 0 κ.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,w,l,e⟩ := b.ready
  have g := Front.walk a.ready
  obtain ⟨_,_,u⟩ := arrive a h g w l e
  obtain ⟨J₀,_,_,_,_,_,_,y,_,x⟩ := u.reached
  have r : History τ (Uncut.change (adjusted s d K f) W) (Front.paint n z.1.1) z univ := by
    refine ⟨?_,b.depth,rfl,fun i _ => b.toll i⟩
    rw [(Phys.printed a.ready.root.data).1,(Phys.printed a.ready.root.data).2]
    exact ⟨_,w.chart⟩
  exact grouped_roll y (Reader.binary τ) x (r.advance g).depth v

namespace ChildrenAt
variable (e : ChildrenAt τ q a κ β K D M W π p P color)
  (h : Formation q s P d times color f K) (w : Joining q r₀ s K f)
include e h w

set_option maxHeartbeats 800000 in
theorem preserve
    (v : PageProof y τ false β T A₀ H₀ (Uncut.change (adjusted s d K f) W)
      (transport D (adjusted s d K f)) π p g G₀)
    (rows : y.rows = a)
    (src : ∀ i : Fin n, c i.val = (D *ᵥ center s f) i) (L : ℕ) :
    StableGroups r₀ (conclude (localInput y c (P s) L)) ∧
      (∀ i j, Recording.label τ i = Recording.label τ j → r₀ i = r₀ j) := by
  have mon : MonoRow (rowBits n y.rows) (color s) (D *ᵥ center s f) := by
    rw [rows]; exact e.mono h
  have same (i j) (u : g i = g j) := w.merge i j (e.sub i j ((v.same i j).mp u))
  have t := w.children e.split
  have a : Enclosed r₀ s (v.hubs (D *ᵥ center s f)) := by
    refine ⟨fun i j k => same i j (congrArg Subtype.val k),?_,w.column.transform t⟩
    intro i j b
    by_cases l : g i = g j
    · exact same i j l
    exact internal_transport t (w.corrected d) i j (fun u => b ((v.uncut.exterior l).symm.trans u))
  exact ⟨a.after (Front.walk (v.stacked src ⟨_,mon⟩ (e.source h))),
    fun i j b => same i j (v.uncut.chart.covers _ _ b)⟩

end ChildrenAt

end

end NR53.Repair.Actual
