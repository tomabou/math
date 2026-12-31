import Rank2.Forest.Renovate

/-! Inspect pivot labels before suppressing an entire update on
an empty complementary panel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical


namespace SlotScan
open Space

variable {m p : ℕ} {A : Wire} {I K : Type} [Field K] [DecidableEq K] [Fintype I]

def stop (Y : Memory m p) (e : I → Line m) (j : Y.nodes) : Bool :=
  decide (Fintype.card (Slots (Y.forest.set j) e) = 0)

def scan (Y : Memory m p) (e : I → Line m) (j : Y.nodes) : Select A Bool :=
  (Flow.first (fun i => .flag (Y.forest.set j (e i).1)) Finset.univ.toList).bind fun it =>
    .label it.isNone

theorem scan_ok (g : Gauge K) (x : A K) (Y : Memory m p) (e : I → Line m) (j : Y.nodes) :
    Selects g (scan Y e j) x (fun b => b = stop Y e j) (Fintype.card I*2) 0 := by
  have h := Selects.first (g:=g) (a:=x) (w:=1) (h:=0)
    (l:=Finset.univ.toList) (F:=fun i => Y.forest.set j (e i).1)
    (q:=fun i => .flag (Y.forest.set j (e i).1)) (fun _ _ => ⟨rfl,le_rfl,le_rfl⟩)
  rw [Finset.length_toList,Finset.card_univ] at h
  refine h.map ?_
  rintro (_|i) ht
  · have hn : IsEmpty (Slots (Y.forest.set j) e) :=
      ⟨fun i => Bool.false_ne_true ((ht i.val (by simp)).symm.trans i.property)⟩
    simp [stop]
  have hn : Fintype.card (Slots (Y.forest.set j) e) ≠ 0 :=
    fun he => (Fintype.card_eq_zero_iff.mp he).elim ⟨i,ht.2⟩
  simp [stop,hn]

def run (Y : Memory m p) (e : I → Line m) : Select A (Y.nodes → Bool) :=
  Flow.collect (scan Y e)

theorem scanned (g : Gauge K) (x : A K) (Y : Memory m p) (e : I → Line m) :
    Selects g (run Y e) x (fun t => t = stop Y e) (2*m*Fintype.card I) 0 := by
  have h := Selects.collect (F:=scan Y e) (U:=fun j b => b = stop Y e j)
    (v:=fun _ => Fintype.card I*2) (scan_ok g x Y e)
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at h
  have hi : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  exact (h.weaken ((Nat.mul_le_mul_right _ hi).trans_eq
    (show m*(Fintype.card I*2) = 2*m*Fintype.card I by ring)) le_rfl).change
      fun _ h => funext h

theorem call (Y : Memory m p) (e : I → Line m)
    {J : Type*} {W : J → Wire} {P : ∀ j, W j K → Prop}
    {k : (Y.nodes → Bool) → Flow A W} {w h : ℕ} {g : Gauge K} {x : A K}
    (hk : Arrives g (k (stop Y e)) x P w h) :
    Arrives g ((run Y e).bind k) x P (2*m*Fintype.card I+w) h := by
  refine (Arrives.bind (v:=w) (b:=h) (scanned g x Y e) ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
  rintro _ _ ⟨rfl,rfl⟩
  exact hk

end SlotScan
end Rank2.Forest
