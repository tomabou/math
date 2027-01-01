import FastLDMI.Tier.Stored
import FastLDMI.Repair.Reindex

/-!
# Entering the pending phase from an ordinary chart

The map on one component is the screen of its physical matrix in the
stored basis. On a forest the direct sum of these maps is defined even
when the records refer to subregions of an older layer.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {Q : Input V K}

def plain (Q : Input V K) : Book V K := ⟨Q,fun _ => 0,fun _ => True⟩

def OnPart (Q : Input V K) (C : V → Prop) (L : Matrix V V K) (M : Polar.Change V K) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → block e M = screen (L.submatrix e e) (Q.mat.submatrix e e)

def Glued (Q : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K)
    (M : Polar.Change V K) :=
  (∀ i j, C (slot i) → C (slot j) → M i j ≠ 0 → x.m (slot i) = x.m (slot j)) ∧
  ∀ h, OnPart Q (region C x.m h) L M

omit [Fintype V] [DecidableEq V] in
theorem plain_tile (s : OnPart Q C L M) (c : Span C e) (q : V → ℤ) :
    (plain Q).tile e q M = Q.tile e q L := by
  simp [plain,Book.tile,Input.tile,s c]

theorem onPart (Q : Input V K) (C : V → Prop) (L : Matrix V V K) :
    ∃ M, OnPart Q C L M := by
  classical
  let z := (Subtype.val : Subtype C → V)
  let U := screen (L.submatrix z z) (Q.mat.submatrix z z)
  let re : (i : H V) → C (slot i) → H (Subtype C)
    | inl i, p => inl ⟨i,p⟩
    | inr i, p => inr ⟨i,p⟩
  let M := Matrix.of fun i j =>
    if a : C (slot i) then if b : C (slot j) then U (re i a) (re j b) else 0 else 0
  have y : block z M = U := by
    ext i j
    rcases i with ⟨i,m⟩|⟨i,m⟩ <;> rcases j with ⟨j,n⟩|⟨j,n⟩ <;>
      simp [M,block,slot,both,z,m,n,re]
  refine ⟨M,?_⟩
  intro W _ _ e s
  obtain ⟨p,d⟩ := s.equiv (Span.subtype C)
  have g : z ∘ p = e := funext d
  rw [← g,← block_block,y]
  have z' : block p U = U.submatrix (Arbor.both p) (Arbor.both p) := rfl
  rw [z',Arbor.screen_reindex]
  simp only [submatrix_submatrix]

theorem glue (Q : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K) :
    ∃ M, Glued Q C x L M := by
  choose N p using fun h => onPart Q (region C x.m h) L
  let M := Matrix.of fun i j =>
    if x.m (slot i) = x.m (slot j) then N (x.m (slot i)) i j else 0
  refine ⟨M,?_,?_⟩
  · intro i j a b n
    by_contra e
    exact n (if_neg e)
  intro h U _ _ e s
  rw [← p h s]
  apply block_eq s
  intro i j u v
  simp [M,u.2,v.2]

namespace Glued
variable (a : Glued Q C x L M)
include a

omit [Fintype V] [DecidableEq U] in
theorem localMap (s : Span C e) : Local (name (x.m ∘ e)) (block e M) := by
  intro i j n
  apply name_eq.mpr
  have k := a.1 _ _ ((both_span s).mem i) ((both_span s).mem j) n
  simpa only [Function.comp_apply,spot] using k

theorem assemble (w : Surface Q C x L) (s : Span C e) :
    slide (x.B.submatrix e e) * block e M = screen (L.submatrix e e) (Q.mat.submatrix e e) := by
  have k := congrArg Table.map (w.weave s)
  have t : (Table.join (name (x.m ∘ e)) (Q.pieces e x.q L (name (x.m ∘ e)))).map =
      block e M := by
    have eq : Q.pieces e x.q L (name (x.m ∘ e)) =
        (plain Q).parts e x.q M (name (x.m ∘ e)) :=
      funext fun i => (plain_tile (a.2 i.val) (w.child s i) x.q).symm
    rw [eq,(plain Q).join_tile _ _ _ _ (fun i j h => name_eq.mpr (w.mates s _ _ h)) (a.localMap s)]
    rfl
  rw [← t]
  exact k

theorem sheet (w : Surface Q C x L) (sk : Alt Q.mat) :
    Sheet (plain Q) C x M := by
  classical
  have r := w.skew (Span.subtype C) sk
  refine ⟨w.fixed,?_,a.1,w.price,fun i j m n => r.skew ⟨i,m⟩ ⟨j,n⟩,
    fun i m => r.diag ⟨i,m⟩,fun i j m n t y => t (w.between m n y)⟩
  intro i u
  have g := w.faces i u
  have b : Atom (plain Q) .empty (region C x.m (x.m i)) M Q.mat L :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,sk,a.2 (x.m i)⟩
  apply b.face g
  intro y
  exact ⟨fun j => ⟨fun d => (g.isolated _ g.center y _ d).symm,
    fun p => p.symm ▸ g.center⟩,y,g.point y⟩

end Glued

end
end FastLDMI.Tier
