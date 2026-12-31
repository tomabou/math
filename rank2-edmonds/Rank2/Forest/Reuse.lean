import Rank2.Forest.Raster

/-! Reuse any previously stored cell at the same address, including
one in a small component that was merged into another component.
For the bill we only need that all donor cells are reused. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
noncomputable section
namespace Rank2.Forest
open Internal Space Matrix Code Run Charge
open scoped Classical

variable {m p h w t : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Fintype J]
    [Online.Address J] [Field K] [DecidableEq K]
    {A D D' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {l : Stands D Y e} {u : Stands D' Z (Sum.elim e q)} {r : Renovate Y Z e q}
    {g : Gauge K} {x : A K} {C M : Mid m K} {b : Canvas.Display A Y}
    {L : Matrix (Line m) J K} {R : Matrix J (Line m) K}
    {a : Bank A (Line m) J} {c : Bank A J (Line m)}
    {y : Bank A (Line m) (Line m)}

namespace Canvas

def reuse (l : Stands D Y e) (b : Display A Y)
    (a : Bank A (Line m) J) (c : Bank A J (Line m)) (y : Bank A (Line m) (Line m))
    (i : Site m) : Code A Scalar :=
  if ht : Hit l i then
    .add (b (some ht.choose) i.1 i.2) (Bank.fixed a c i.1 i.2)
  else y i.1 i.2

def revise (l : Stands D Y e) (u : Stands D' Z (Sum.elim e q))
    (b : Display A Y) (a : Bank A (Line m) J) (c : Bank A J (Line m))
    (y : Bank A (Line m) (Line m)) : Code A (Raster u) :=
  .tab fun z => reuse l b a c y z.val

omit [Fintype T] in
theorem reuse_meets (r : Renovate Y Z e q)
    (hb : Shows g b x l C h)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hy : Delivers g y x M w h) (hm : M = C+L*R) (i : Site m) (j : Z.nodes) :
    Meets ((reuse l b a c y i).run (height g) x) (M i.1 i.2)
      (cellCost (Fintype.card J) + if i ∉ region l (r.source j) then w else 0)
      (cellPeak (Fintype.card J) h) := by
  unfold reuse
  split
  · next he =>
    rw [hm]
    exact ((hb _ _ he.choose_spec).add (ha.fixed hc _ _)).meets.weaken
      (Nat.le_add_right _ _) le_rfl
  · next he =>
    have ho : i ∉ region l (r.source j) := by
      cases r.source j with
      | none => simp
      | some o => exact fun hv => he ⟨o,hv⟩
    rw [ite_eq_left ho]
    exact (hy _ _).meets.weaken (Nat.le_add_left _ _) (by unfold cellPeak; omega)

theorem row_fee' {J : Type} [DecidableEq J] (S T : Finset J) (f : J → ℕ)
    (d w : ℕ) (hh : ∀ i ∈ T, f i ≤ d+(if i ∉ S then w else 0)) :
    (∑ i : ↥T, (f i.val+2)) ≤ T.card*(d+2) + (T \ S).card*w := by
  have he := Finset.sum_le_sum (s := T) (f := fun i => f i+2)
    (g := fun i => d+2+(if i ∉ S then w else 0)) (fun i hi => by
      have h := hh i hi; omega)
  have hs : T.filter (fun i => i ∉ S) = T \ S := by ext; simp
  rw [Finset.sum_subtype T (p := fun i => i ∈ T) (fun _ => Iff.rfl)
    (fun i => f i+2)] at he
  apply he.trans
  rw [Finset.sum_add_distrib,←Finset.sum_filter,hs,Finset.sum_const,
    Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact le_rfl

theorem revised (r : Renovate Y Z e q)
    (hw : ∀ j, (requested u (some j) \ requested l (r.source j)).card ≤ t)
    (hb : Shows g b x l C h)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hy : Delivers g y x M w h) (hm : M = C+L*R) :
    Meets ((revise l u b a c y).run (height g) x) (samples u M)
      (updatedCost m (Fintype.card (I ⊕ T)) (added Y Z + number (rise Y Z))
        t w (Fintype.card J)) (cellPeak (Fintype.card J) h) := by
  have he := reuse_meets r hb ha hc hy hm
  rw [revise,run]
  refine ⟨funext fun z => (he z.val z.property.choose).1,?_,Finset.sup_le fun i _ =>
    (he i.val i.property.choose).2.2⟩
  simp only [Run.tab]
  rw [← Equiv.sum_comp (transfer u)]
  simp only [Cells,Fintype.sum_sigma]
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (billed r l u w (cellCost (Fintype.card J)) hw)
  refine Finset.sum_le_sum fun j _ => ?_
  exact row_fee' _ _ (fun i => ((reuse l b a c y i).run (height g) x).work)
    _ _ (fun i _ => (he i j).2.1)
end Canvas

namespace Curtain
theorem materialized [DecidableEq I] {v : Renovate.Storage Y e} {t : v.wire K}
    {U : Matrix I (Line m) K} {B : Bool}
    (hv : Staged g (Renovate.load v) t U (Renovate.limit m h))
    (hc : Small g h C) :
    Holds B (materialize v) g (t,Canvas.samples (Renovate.load v) C) U C h :=
  fun _ => ⟨hv,Canvas.covered_ok ⟨rfl,le_rfl,le_rfl⟩ (hc.mono (Renovate.raised ..))⟩

/-- Charge the complete row × pivot setup, including empty roots.
The online proof pays for all indexing and frame preparation as
well as this explicit initialization. -/
def reserve (A : Wire) (m : ℕ) (I : Type) [Fintype I] : Code A A :=
  .keep (.tab fun _ : Fin m => .tab fun _ : I => .flag false) .fst

theorem reserve_meets (m : ℕ) (I : Type) [Fintype I] :
    Meets ((reserve A m I).run (height g) x) x (m*(Fintype.card I*3+2)) 0 := by
  apply Meets.weaken (w:=Fintype.card (Fin m)*(Fintype.card I*(1+2)+2)+0) (h:=max 0 0)
  · exact keep_meets (Code.tab_meets fun _ => Code.tab_meets fun _ =>
      (show Meets ((Code.flag (A:=A) false).run (height g) x) false 1 0 from
        ⟨rfl,le_rfl,le_rfl⟩)) ⟨rfl,le_rfl,le_rfl⟩
  · rw [Fintype.card_fin,Nat.add_zero]
  · exact le_rfl

theorem reserve_bound (m n u v : ℕ) :
    m*(n*3+2)+(u+v) ≤ 70*m*levels m+(2*m*n+(u+
      (ColumnSheet.price m n+(ColumnSheet.price m n+v)))) := by
  have h₁ : 1 ≤ levels m := by unfold levels;omega
  have h₂ := Nat.mul_le_mul_left (70*m) h₁
  unfold ColumnSheet.price width
  nlinarith [Nat.zero_le (m*n)]
end Curtain
end Rank2.Forest
