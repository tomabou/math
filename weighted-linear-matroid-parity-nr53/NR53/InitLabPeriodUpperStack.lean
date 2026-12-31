import NR53.InitLabPeriodUpperTree
import NR53.InitLabPeriodAssembly
import NR53.InitLabPeriodBadge

/-! The revised child stack is exactly the one read by popping each new parent card. No extra data is inserted in the old matrix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}

section
variable {B : Plate F n} {P : FamilyOut F (Fin n)} {u : Fin n → Pile F}

theorem child_eq (q : Verified x C root s) (w : B.Points u (cell x d j))
    (y : B.Inside s j (cell x d j) P)
    (e : ∀ i ∈ cell x d j, Pile.Same (u i) (past x d i))
    (v : b ∈ centers B.pin (cell x d j)) :
    B.cell b = cell x (d+1) b := by
  have p₀ := e b v.1
  have g := (w.exists_at _ v.1).trans_eq p₀.height
  rw [past_depth] at g
  have a : b ∈ cell x (d+1) b := by
    refine ⟨by omega,?_⟩
    rw [← next_label,← p₀.last (w.exists_at _ v.1),w.head _ v.1,v.2]
  exact (child_cell (q.layer d) v.1 a (w.change (fun i m => Or.inr (e i m))) y).2.symm

theorem revise_points (w : B.Points u L)
    (e : ∀ i ∈ L, Pile.Same (u i) (past x d i)) {a : Tables} (v : SeenTo a (d+1) L)
    (parts : Fin n → FamilyOut F (Fin n)) :
    (revise B (past (trimmed n a x) (d+1)) parts).Points (past (trimmed n a x) d) L := by
  have b := w.change (fun i m => Or.inr (e i m))
  have h (i) (l : i ∈ L) := seen_upper x v l (b.exists_at _ l)
  refine ⟨fun i m => (h i m).1,?_,?_,?_,?_⟩
  · intro i _
    rw [revise,past_lower]
    exact Pile.Same.refl _
  · intro i m
    rw [(h i m).2]
    exact b.head _ m
  · intro i m
    rw [(h i m).2]
    exact b.coeff _ m
  intro i m k l
  rw [(h i m).2]
  exact b.entry _ m _ l

end

/-! A virtual bottom has a single identity card. All ancestors above it continue to realize their own stars at every admissible stretch. -/
section
variable {P : FamilyOut F (Fin n)} {u : Fin n → Pile F}

theorem replace_child (w : Verified x C root s) (z : r ≤ n) (m : Shelf s p u j L P)
    (d : ℕ) (l : L = cell x d j)
    (e : ∀ i ∈ L, Pile.Same (u i) (past x d i))
    (a : SeenTo (tables n r D H x) d L) :
    ∃ Q, Shelf s p (past (trimmed n (tables n r D H x) x) d) j L Q := by
  induction m generalizing d with
  | @flat p u j L P g b h y =>
    exact ⟨P,.flat g b (fun i z => (seen_length x a z).trans
      ((e i z).len.symm.trans (h _ z))) y⟩
  | @high p u j L P B t g b h y k points info low _ ok ih =>
    subst L
    by_cases v : Virtual r H x D d j
    · have f := virtual_shelf (F:=F) g b w.odd B.price h
      refine ⟨_,f.move (fun i l => (k i l).symm) ?_⟩
      intro i l
      rw [← y _ g,(e j g).len]
      exact visible_card w z v l
    have next := visible_next w z a v
    let y' := trimmed n (tables n r D H x) x
    have child (i) (o : i ∈ centers B.pin (cell x d j)) :
        ∃ Q, Shelf s B.price (past y' (d+1)) i (B.cell i) Q := by
      refine ih i o (d+1) (child_eq w points info e o) ?_
        (fun k f => next k (info.subset _ o f))
      intro k f
      have c := info.subset i o f
      rw [past_lower]
      exact (points.from_old _ c).trans ((e _ c).prev (points.exists_at _ c))
    let parts (i : Fin n) := if b : i ∈ centers B.pin (cell x d j)
      then (child i b).choose else P
    have children : Subtrees B s (cell x d j) (past y' (d+1)) parts := by
      intro i m
      rw [show parts i = _ from dite_eq_left m]
      exact (child i m).choose_spec
    refine ⟨_,assemble_shelf w.odd h g b k info low (ok _ h) ?_ (revise_points points e next parts)
      children⟩
    exact fun i t => (seen_length x a t).trans ((e _ t).len.symm.trans (y _ t))

end

/-! The trimmed cabinet is immediately accepted by the existing numerical walk with its original root matrix and current prices. -/
section
variable {U G : Type} [Fintype U] {B : Family F (Fin n) U}
  {R : Hubs B G} {P : G → FamilyOut F (Fin n)}

theorem Verified.trimmed_stack (q : Verified x C root s) (z : r ≤ n)
    (o : Front.paint n x.1.1 = s) (a : Stacked R x P) (D H : ℕ) :
    ∃ Q, Stacked R (trimmed n (tables n r D H x) x) Q := by
  subst s
  have l (k) : {i | R.ofAxis i = k} = cell x 0 (R.hub k) := by
    rw [level_zero q,(Phys.printed a.root.data).1]
    ext i
    simp only [Set.mem_ofPred_eq,Wedge.home]
    exact ⟨fun e => congrArg R.hub e,fun e => (R.own _).symm.trans
      ((congrArg R.ofAxis e).trans (R.own _))⟩
  choose Q h using fun k => replace_child (D:=D) (H:=H) q z (a.saved k) 0 (l k)
    (fun _ _ => Pile.Same.refl _) (fun _ _ _ => Nat.zero_le _)
  exact ⟨Q,a.root,a.clean,h⟩

def upperDepot (z : Depot F) (a : Tables) : Depot F :=
  (z.1,branchesAt z.1.1.1.1.1 a (start z 0))

end

end NR53.Branched.Rescan.Period
