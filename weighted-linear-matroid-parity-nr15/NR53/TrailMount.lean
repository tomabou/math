import NR53.TrailBoard
import NR53.TrailOpen

/-! The side, price and parity equations for a newly exposed wire. Its old component lies one edge farther from the centre. -/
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

section

theorem Sound.permits (h : T.Sound D s w root a p M) (q : Shears s p a j c) (d : ℕ) :
    T.toFieldBook.OpenSite D root (T.piece a j) d (s j) (p j) (embed T.port (wiredPivot j c)) := by
  refine ⟨q.sign,?_,?_,?_,?_,?_⟩
  · intro i k u
    simp only [piece,Set.mem_ofPred_eq,h.original,h.cover i k u]
  · intro e
    simp only [piece,Set.mem_ofPred_eq,h.pair e]
  · intro e x v y z
    simp only [piece,Set.mem_ofPred_eq,h.held e x v y z]
  · intro x y v
    rw [Trail.dist_old,ite_eq_left (show x ∈ T.piece a j ↔ y ∈ T.piece a j by simp only [piece,Set.mem_ofPred_eq,h.inside x y v]),add_zero]
    exact (h.fits.legal x y v).2
  · intro x z
    have e : ∃ i, x = T.port i := Classical.byContradiction fun r => z (embed_out (not_exists.mp r) _)
    obtain ⟨i,rfl⟩ := e
    rw [embed_at T.port.injective] at z
    obtain ⟨r,g,v⟩ := q.near' i z
    exact ⟨show a (T.anchor (T.port i)) = a j by rw [h.center,r],(h.sign i).trans g,
      by rw [h.price]; omega⟩

variable (h : T.Sound D s w root a p M)
include h
theorem Sound.build_price (c : I → F) (j : I) (d : ℕ) (i : I) :
    (T.build s p a j c d).fee ((T.build s p a j c d).port i) =
      spread p a j d i + (D.extend (T.piece a j) d).depth ((T.build s p a j c d).port i) := by
  change Skew.cons (p j + d) (Skew.cons (-p j) T.fee) (promote T.port j i) =
    spread p a j d i + (D.extend (T.piece a j) d).depth (promote T.port j i)
  by_cases e : i = j
  · subst i
    rw [promote_at,Trail.depth_head]
    simp [spread]
  rw [promote_ne e,Trail.depth_old]
  change T.fee (T.port i) = _
  simp only [piece,Set.mem_ofPred_eq,h.center,h.price,spread,ite_eq_right e]
  split <;> omega

theorem Sound.build_parity (c : I → F) (j : I) (d : ℕ) (x : Extended V) :
    let U := T.build s p a j c d
    (U.fee x - (D.extend (T.piece a j) d).depth x) % 2 = spread p a j d (U.anchor x) % 2 := by
  dsimp only
  rcases x with _|(_|x)
  · change (p j + d - (D.extend (T.piece a j) d).depth none) % 2 = spread p a j d j % 2
    rw [Trail.depth_head]; simp [spread]
  · change (-p j - (D.extend (T.piece a j) d).depth (some none)) % 2 = spread p a j d j % 2
    rw [Trail.depth_tip]; simp only [spread,↓reduceIte]; omega
  change (T.fee x - (D.extend (T.piece a j) d).depth (oldAt x)) % 2 =
    spread p a j d (T.anchor x) % 2
  rw [Trail.depth_old]
  have := h.parity x
  simp only [piece,Set.mem_ofPred_eq,spread]
  by_cases g : a (T.anchor x) = a j <;> by_cases y : T.anchor x = j <;>
    simp only [g,y,↓reduceIte] at * <;> omega

end

/-! One new wire realizes the prescribed linear coordinate change with the original block and all price conditions intact. -/
theorem Sound.mount (h : T.Sound D s w root a p M) (q : Shears s p a j c) (d : ℕ) :
    (T.build s p a j c d).Sound (D.extend (T.piece a j) d) s w root a (spread p a j d) (fun B => M (singleShear j c B)) := by
  have z := h.permits q d
  refine ⟨h.fits.permitted z,h.pairFee,h.original,?_,?_,h.cover,?_,?_,?_,
    h.build_price c j d,h.build_parity c j d,?_⟩
  · intro i
    change Skew.cons j (Skew.cons j T.anchor) (promote T.port j i) = i
    by_cases e : i = j
    · rw [e,promote_at]; rfl
    rw [promote_ne e]
    exact h.center i
  · rintro (_|e)
    · rfl
    exact h.pair e
  · rintro (_|e) x v y u
    · exact (held_joint j x v).trans (held_joint j y u).symm
    obtain ⟨x,b,rfl⟩ := v
    obtain ⟨y,c,rfl⟩ := u
    exact h.held e x b y c
  · rintro (_|(_|x)) (_|(_|y)) v
    · rfl
    · rfl
    · exact (v rfl).elim
    · rfl
    · rfl
    · exact (show a (T.anchor y) = a j from (z.fresh y v).1).symm
    · exact (v neg_zero).elim
    · have e : -(embed T.port (wiredPivot j c) x) ≠ 0 := v
      exact (z.fresh x (neg_ne_zero.mp e)).1
    exact h.inside x y v
  · intro i
    change Skew.cons (s j) (Skew.cons (-s j) T.side) (promote T.port j i) = s i
    by_cases e : i = j
    · rw [e,promote_at]; rfl
    rw [promote_ne e]
    exact h.sign i
  · intro B g S t
    change NonsingularOn (Skew.attach T.mat T.port j c + plug (promote T.port j) B)
      (T.names.grow.keep S) ↔ NonsingularOn (M (singleShear j c B)) S
    rw [Names.keep_grow,attach_iff g]
    exact h.models _ (single_alt g j c) S t

end Board

end NR53.Phys
