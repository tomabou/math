import NR53.TrailOpen
import NR53.TrailBoard
import NR53.ColorWire

/-! All contacts between opposite colours cross with at least one unit of slack. Contacts already installed stay inside a single component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}

variable {L : Set V} {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}

variable {b : I → I} {M : Matrix I I F → Matrix I I F}
variable {T : Board F I E V}
namespace Board
variable (h : T.Sound D s w root a p M)
include h

theorem Sound.dark_iff (x : V) :
    x ∈ T.dark p ↔ (T.fee x - D.depth x) % 2 = 1 := by
  rw [h.parity]; rfl

theorem Sound.colors (q : Legal s p B) (r : ∀ i k, a i = a k → p i % 2 = p k % 2) :
    (T.finish p B).Projected (D.extend (T.dark p) 1) s root := by
  have f := h.contacts q
  apply f.permitted
  refine ⟨Or.inl rfl,?_,?_,?_,?_,fun _ e => (e rfl).elim⟩
  · intro i k e
    change p (T.anchor (T.names.first i)) % 2 = 1 ↔ p (T.anchor (T.names.first k)) % 2 = 1
    rw [h.original,h.original,r i k (h.cover i k e)]
  · intro e
    change p (T.anchor (T.names.extra e false)) % 2 = 1 ↔ p (T.anchor (T.names.extra e true)) % 2 = 1
    rw [h.pair]
  · intro e x v y u
    change p (T.anchor x) % 2 = 1 ↔ p (T.anchor y) % 2 = 1
    rw [r _ _ (h.held e x v y u)]
  intro x y e
  have b : D.dist x y ≤ T.fee x + T.fee y := (f.legal x y e).2
  change (D.extend (T.dark p) 1).dist (oldAt x) (oldAt y) ≤ T.fee x + T.fee y
  rw [Trail.dist_old]
  split
  · omega
  rename_i m
  have w : T.mat x y = 0 := by
    by_contra t
    apply m
    change p (T.anchor x) % 2 = 1 ↔ p (T.anchor y) % 2 = 1
    rw [r _ _ (h.inside x y t)]
  change T.mat x y + plug T.port B x y ≠ 0 at e
  rw [w,zero_add] at e
  obtain ⟨i,k,rfl,rfl,v⟩ := plug_hit e
  change ¬(p (T.anchor (T.port i)) % 2 = 1 ↔ p (T.anchor (T.port k)) % 2 = 1) at m
  rw [h.center,h.center] at m
  have := (q.price i k v).1
  have := D.via (T.port i) (T.port k)
  rw [h.price,h.price]
  omega

theorem Sound.even_finish (B : Matrix I I F) (x : Extended V) :
    ((T.finish p B).fee x - (D.extend (T.dark p) 1).depth x) % 2 = 0 := by
  change (Skew.cons ((-1:ℤ) + (1:ℕ)) (Skew.cons (-(-1:ℤ)) T.fee) x -
    (D.extend (T.dark p) 1).depth x) % 2 = 0
  rcases x with _|(_|x)
  · rw [Trail.depth_head]; norm_num [Skew.cons]
  · rw [Trail.depth_tip]; norm_num [Skew.cons]
  change (T.fee x - (D.extend (T.dark p) 1).depth (oldAt x)) % 2 = 0
  rw [Trail.depth_old]
  split <;> rename_i u <;> rw [h.dark_iff] at u <;> omega

theorem Sound.terminal (q : Alt B) (S : Set I) (u : Saturated root S) :
    (T.finish p B).keepAt S ↔ NonsingularOn (M B) S := by
  change NonsingularOn (stopper (T.mat + plug T.port B) 0 0) (T.names.grow.keep S) ↔ _
  have e : biv (0 : V → F) 0 = 0 := sub_self _
  rw [Names.keep_grow,stopper_iff,e,add_zero,h.models B q S u]

end Board

end NR53.Phys
