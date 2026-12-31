import Rank2.Large.Layers

/-! A history at level j is valid relative to the equations of
level j−1. When an earlier level is refined, untouched histories
are already valid relative to the stronger equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Submodule

variable {m : ℕ} {J K : Type} [Field K] [Fintype J]
  {e e' : Epoch m J K} {V W : Submodule K (Line m → K)}

def Epoch.after (e : Epoch m J K) (V : Submodule K (Line m → K)) := {e with input := V}

theorem Epoch.Continues.after (h : e.Continues e') (hv : V ≤ W) :
    (e.after V).Continues (e'.after W) :=
  ⟨h.same,h.rows,h.down,h.right,hv⟩

theorem Epoch.Continues.refl (e : Epoch m J K) : e.Continues e :=
  ⟨rfl,le_rfl,fun _ h => h,le_rfl,le_rfl⟩

namespace Layers
variable {B T O : Type} [Fintype B] [Fintype T] [Fintype O]
  {n s a N b : ℕ} {S : B → Finset T} {g : Gauge K}
  {p q : Zones (Fin m)} {A : Matrix (Line m) T K}
  {x y : Layers B T K m s n}

def Sound (g : Gauge K) (N b : ℕ) (A : Matrix (Line m) T K)
    (p : Zones (Fin m)) (S : B → Finset T) :
    (e : Epoch m J K) → {n : ℕ} → Layers B T K m s n → Prop
  | _,_,.nil => True
  | e,_,.cons h x => h.Ready g N b A p S ∧ Recorded e h.V ∧
      Sound g N b A p S (e.after h.V) x

omit [Fintype B] [Fintype T] in
theorem Sound.later (h : Sound g N b A p S e x)
    (hp : p.Later q) (he : e.Continues e') : Sound g N b A q S e' x := by
  induction x generalizing e e' with
  | nil => trivial
  | cons y x ih =>
    rw [Sound] at h ⊢
    exact ⟨h.1.later hp,h.2.1.later he,ih h.2.2 (he.after le_rfl)⟩

omit [Fintype B] [Fintype T] in
theorem Sound.advance (h : Sound g N b A p S (e.after V) x)
    (hv : V ≤ W) : Sound g N b A p S (e.after W) x :=
  h.later (.refl p) ((Epoch.Continues.refl e).after hv)

theorem Survey.after {C Z : Matrix (Line m) (Line m) K}
    {L : Matrix O (Line m) K}
    (hs : Survey a p e C Z L) (hc : ∀ i, Credit p C e.rhs Z L V i)
    (hr : Recorded e V) {P : Matrix (Line m) (Line m) K} {F : Finset (Line m)}
    (hp : Chart P F V) :
    Survey a p (e.after V) C Pᵀ L :=
  ⟨hs.valid,hs.separate,Prior.next hc (hr.sub.trans hs.inputs.ge) hp.ann,hs.changes,hs.same,hp.ann⟩

omit [Fintype B] [Fintype T] in
theorem common_rows {L : Matrix O (Line m) K} (h : Rows L (common x)) (hy : Grows x y) :
    Rows L (common y) := h.mono hy.mono

end Layers
end Rank2.Large
