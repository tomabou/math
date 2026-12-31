import Rank2.Forest.ExposureTags

/-! The augmented window includes the moving site. All original
slots survive a choice avoiding its nonzero axis polynomials. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n d f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

open Pencil Transfer
open Internal.Bridge (spike)
open Internal.Bundle (subL subB subR)
variable {G : Roads m} {a a₀ : Left m K} {b b₀ : Right m K} {C C₀ R : Mid m K}
variable {p : ℕ} {M N D : Surface m K} {ι : Fin n → Fin m} {κ : Fin p → Fin n}
    {q : Fin n} {s : K} {σ : Fin 6 → Fin m} {S : Schedule m}

def guardList (G : Roads m) (S : Schedule m) :=
  Finset.univ.image (fun i => Tag.edge i i) ∪ G.schedule ∪ S

theorem guardList_size (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m) :
    (guardList G S).card ≤ 19*m := by
  let D := Finset.univ.image (fun i : Fin m => Tag.edge i i)
  have hh : D.card ≤ m := Finset.card_image_le.trans (by simp)
  have hh' := Finset.card_union_le D G.schedule
  exact (Finset.card_union_le ..).trans (by
    have := G.size_schedule
    change (D ∪ G.schedule).card + S.card ≤ _
    omega)

theorem guard_active (h : KeepsOn (guardList G S) M N) (ha : Live M) : Live N := by
  intro i _
  let p : Tag m := .edge i i
  have hp : p ∈ guardList G S := by
    simp only [guardList,Finset.mem_union]
    exact .inl (.inl (Finset.mem_image_of_mem (fun i => Tag.edge i i) (Finset.mem_univ i)))
  exact Keeps.active (h p hp) (ha.window _) 0 rfl

theorem guard_roads (h : KeepsOn (guardList G S) M N) {i j : Fin m} (e : (i,j) ∈ G.arcs) :
    Retains (window M (Tag.edge i j).view) (window N (Tag.edge i j).view) := by
  apply h
  simp only [guardList,Finset.mem_union]
  exact .inl (.inr (Finset.mem_image_of_mem (fun p : PairAt m => Tag.edge p.1 p.2) e))

theorem guard_safe (h : KeepsOn (guardList G S) M N) (ho : Operation N.lhs N.mid N.rhs
    M.lhs M.mid M.rhs k) (hm : Safe G M) : Safe G N := by
  refine Shield.transfer hm ho (guard_active h hm.active) ?_ ?_
  · intro i j e
    exact (guard_roads h e).edge (x := 0) (y := 1) (hm.live e)
  intro i j e
  have h₀ : signature M (.pivot i j) ≠ 0 := pivot_iff.mp (hm.invertible e)
  have h₁ : signature N (.pivot i j) ≠ 0 := by
    let α := (Tag.edge i j).view
    change signature N (indexSlot α (.pivot 0 1)) ≠ 0
    change signature M (indexSlot α (.pivot 0 1)) ≠ 0 at h₀
    rw [read_indexSlot] at h₀ ⊢
    exact guard_roads h e (s := .pivot 0 1) h₀
  exact pivot_iff.mpr h₁

def Tag.aug (p : Tag m) (k : Fin m) : Fin 6 → Fin m :=
  ![p.view 0,p.view 1,p.view 2,p.view 3,p.view 4,k]

def reset : Fin 6 → Fin 6 := ![0,1,2,3,4,4]

theorem Tag.reset (p : Tag m) (k : Fin m) :
    p.aug k ∘ Play.reset = p.view := by
  funext i
  cases p <;> fin_cases i <;> rfl

def guardTest (M : Surface m K) (p : Tag m) (k : Fin m) (s : Slot 6) (t : K) :=
  let N := window M (p.aug k)
  Slot.test N.lhs N.mid N.rhs (spike 5 t) s

def Guards (S : Schedule m) (M : Surface m K) (k : Fin m) (t : K) :=
  ∀ p ∈ S, ∀ s, guardTest M p k s 0 ≠ 0 → guardTest M p k s t ≠ 0

theorem Guards.keeps (h : Guards S M k s)
    (hr : regular M.mid (scales (spike k s))) : KeepsOn S M (M.update k s) := by
  intro p hp
  let ι := p.aug k
  let N := window M ι
  have hr' : regular N.mid (scales (spike 5 s)) := (window_reg M ι 5 s).mpr hr
  have hh := of_regular hr'
  have hk : Retains N (N.update 5 s) := by
    rw [update_eq hh]
    intro f hf
    apply (Slot.test_iff hh f).mp
    apply h p hp f
    unfold guardTest
    dsimp only
    rw [Bridge.spike_zero,test_zero]
    exact hf
  have hg := hk.window reset
  rw [show N.update 5 s = window (M.update k s) ι from (window_update M ι 5 s).symm,
    window_window,window_window,show ι ∘ reset = p.view from p.reset k] at hg
  exact hg

end Rank2.Expose.Play

