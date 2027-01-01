import FastLDMI.Crest.Role

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Crest
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
local notation "wing" => (Stash.base C x d h)
local notation "mid" => (Grove.layer C P.mate x d 1)
local notation "next₀" => (Grove.next C P.mate x d 1)
local notation "out" => (Grove.clean C P.mate x d 1)
local notation "root₀" => (peak wing h out)
local notation "prev₀" => (peak wing h x)

variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (k₀ : Huge M a C x d h)
include z₀ w₀ k₀

theorem solo (m : ¬ Many x d h) (s : 2 ≤ M) :
    ∃ l f b r, x.nodes h = .fork l f b r := by
  have y := (in_group z₀ w₀ k₀)
  have e := (z₀.change w₀).old_region (fixed z₀ w₀ k₀) (.inl m)
  have v := z₀.trim.stored h (mem_part.mp y).1
  rw [e.1,← part_def,past z₀ w₀ k₀ m] at v
  have t := s.trans_lt k₀.big
  cases q : x.nodes h with
  | point =>
    rw [q] at v
    cases v with
    | point z =>
      have u : wing ⊆ {h} := fun i w => mem_singleton.mpr ((z.singleton i).mp w)
      have := card_le_card u
      rw [card_singleton] at this;omega
  | pair R J =>
    rw [q] at v
    cases v with
    | pair z =>
      have u : wing ⊆ {h,P.mate h} := fun i w => by simpa using (z.two i).mp w
      exact (t.not_ge ((card_le_card u).trans (card_pair z.ne).le)).elim
  | fork => exact ⟨_,_,_,_,rfl⟩

variable {q₀ : V → K}
theorem add (m : Many x d h) : (next₀).nodes h = .fork 1 d.row x.toBed x.nodes := by
  simp only [unchanged z₀ w₀ k₀,Grove.node,k₀.full,if_pos m]

theorem modify (m : ¬ Many x d h) (y : x.nodes h = .fork l q₀ b r) :
    (next₀).nodes h = .fork (l+1) (Grove.row x d) b r := by
  simp only [unchanged z₀ w₀ k₀,Grove.node,k₀.full,if_neg m,y,Grove.prolong]

omit z₀ w₀ k₀ [DecidableEq K] in
theorem prune (v : x.nodes h = .fork l f b r) :
    (Prune.trim univ x).nodes h = .fork l (Prune.row x) b r := by
  simp only [Prune.trim,Prune.record,if_pos (mem_univ _),v]

theorem live (v : (next₀).nodes h = .fork l q₀ b r) :
    Crown C out root₀ ∧ (root₀).scope = wing ∧ (root₀).hub = h := by
  have e := prune v
  rw [Grove.clean,peak_at e]
  exact ⟨⟨in_group z₀ w₀ k₀,(part_eq z₀ w₀ k₀).symm,⟨_,_,_,_,e,rfl⟩⟩,rfl,rfl⟩

theorem old (m : ¬ Many x d h) (v : x.nodes h = .fork l q₀ b r) :
    Crown C x prev₀ ∧ (prev₀).scope = wing ∧ (prev₀).hub = h := by
  rw [peak_at v]
  exact ⟨⟨in_group z₀ w₀ k₀,(past z₀ w₀ k₀ m).symm,⟨_,_,_,_,v,rfl⟩⟩,rfl,rfl⟩


end
end FastLDMI.Crest
