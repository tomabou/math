import FastLDMI.Arms.ScanActive

/-! # Deterministic survey of active and inactive ordinary pairs -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar Scan

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {X : I → Site V K} {D : Finset I}
    {f r u : V → K} {i : I} {j : V}

def dark (X : I → Site V K) (D : Finset I) (j : V) := ∀ i ∈ D, j ∉ (X i).zone

structure Survey (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (X : I → Site V K) (D : Finset I) : Prop extends Network h B s X D where
  source : ∀ i ∈ D, (X i).off f
  off : ∀ j ∈ s, dark X D j → f j = 0
  vanish : ∀ j ∈ s, dark X D j → ∀ i ∈ D, ∀ v, (X i).inside v → (B *ᵥ v) j = 0
  exact : ∀ r, hit h B s f r ↔ ∃ i ∈ D, ¬ (X i).off r

namespace ScanView

variable {D : Data V K} {R : State V K} {a : Proper D} (q : R.Closed a.model)
include q a

theorem dark_off (w : dark (site D R) (roots R) j) : R.mode j = .off := by
  by_contra n
  exact w _ (root_of_active q n) (mem_site.mpr rfl)

theorem survey (c : Clean D.hub D.B univ) :
    Survey D.hub D.B univ D.c (site D R) (roots R) := by
  refine ⟨network q c,fun _ => source q c.binary,
    fun _ _ k => sleep q (dark_off q k),
    fun _ _ k _ m _ p => dormant q c.binary m p (dark_off q k),?_⟩
  intro r
  rw [← c.binary.pass,← q.detects_iff a,detects q c.binary]

omit q a
variable [DecidableEq K]

theorem compute (d : Axis V) (c : Clean h B univ) (f : V → K) :
    ∃ R y t, Compute d ⟨h,B,f⟩ R y t ∧ t ≤ 42000*(Fintype.card V+1)^2 ∧
      y = R.label ⟨h,B,f⟩ ∧ Survey h B univ f (site ⟨h,B,f⟩ R) (roots R) := by
  have g : Proper (Data.mk h B f) := ⟨c.binary.fix,c.alt⟩
  obtain ⟨R,y,t,_,w,b,k,l,_⟩ := deterministic_static d g
  exact ⟨R,y,t,w,b,l,survey k c⟩

end ScanView

omit [DecidableEq V] in
theorem kernel_congr {A : Matrix V V K} {g v : V → K}
    (a : KernelTest A t g v) (b : ∀ i ∈ t, ∀ j ∈ t, A i j = B i j)
    (e : ∀ i ∈ t, g i = f i ∧ v i = r i) :
    KernelTest B t f r := by
  intro z c d n k l m
  have y (x y : V → K) (v : ∀ i ∈ t, x i = y i) : x ⬝ᵥ z = y ⬝ᵥ z :=
    (dotProduct_comm _ _).trans ((support_dot n v).trans (dotProduct_comm _ _))
  refine a z c d n ((y _ _ fun _ q => (e _ q).1).trans k)
    ((y _ _ fun _ q => (e _ q).2).trans l) ?_
  intro i p
  have j : (A *ᵥ z) i = (B *ᵥ z) i := y _ _ (b i p)
  rw [j,m i p];simp [(e i p).1,(e i p).2]

omit [DecidableEq V] in
theorem hit_congr {A : Matrix V V K} {g v : V → K}
    (a : hit h A s g v) (b : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j)
    (e : ∀ i ∈ s, g i = f i ∧ v i = r i) :
    hit h B s f r := by
  obtain ⟨t,l,n,k⟩ := a
  exact ⟨_,l,n,kernel_congr k (fun _ x _ y => b _ (l x) _ (l y))
    (fun _ x => e _ (l x))⟩

end FastLDMI.Arms
