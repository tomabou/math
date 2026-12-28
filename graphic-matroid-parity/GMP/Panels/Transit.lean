import GMP.Panels.Diagnose
import GMP.Panels.PrivateCheck

/-!
# A common account for physical probes

The numerical state and the auxiliary pairing are fixed through an
inspection. Scalar memory, including an amortized search structure,
may change. A search carries unresolved reports forward.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors

variable {S T V : Type}

structure Account (S : Type) where
  valid : S → Prop
  credit : S → ℕ
  spare : S → ℕ
  pending : S → Issue → Prop

structure Transit (M : Account S) (s t : S) (cost cap : ℕ) : Prop where
  valid : M.valid t
  carry : ∀ z, M.pending s z → M.pending t z
  spare : M.spare t ≤ M.spare s
  paid : cost + M.credit t ≤ M.credit s + cap

abbrev Charge (M : Account S) (s : S) (r : Run (S × T)) (k : ℕ) :=
  Transit M s r.1.1 r.2 k

variable {M : Account S} {s t v : S} {c d k e : ℕ}

theorem Transit.pad (h : Transit M s t c k) {w : ℕ} (extra : d + k ≤ c + w) :
    Transit M s t d w :=
  ⟨h.valid,h.carry,h.spare,by have l := h.paid; omega⟩

theorem Transit.combine (h : Transit M s t c k) (g : Transit M t v d e) :
    Transit M s v (c+d) (k+e) :=
  ⟨g.valid,fun z p => g.carry _ (h.carry z p),g.spare.trans h.spare,
    by have a := h.paid; have b := g.paid; omega⟩

theorem Transit.chain {w r : ℕ} (h : Transit M s t c k) (g : Transit M t v d e)
    (limit : w + k + e ≤ c + d + r) :
    Transit M s v w r :=
  (h.combine g).pad (by omega)

theorem Transit.refl (h : M.valid s) : Transit M s s 0 0 :=
  ⟨h,fun _ x => x,le_rfl,by simp⟩

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j : Fin n}

/-- Both the recognized action and the scalar resource bound. -/
def Decision (M : Account S) (L : Guide B) (u : Front (Fin n)) (i j : Fin n)
    (s : S) (r : Run (S × Alert)) (k : ℕ) : Prop :=
  Charge M s r k ∧ Safe L u (M.pending r.1.1) i j r.1.2

theorem Decision.pad {r : Run (S × Alert)} (h : Decision M L u i j s r k)
    (extra : k ≤ e) : Decision M L u i j s r e :=
  ⟨h.1.pad (by omega),h.2⟩

theorem Decision.chain {r : Run (S × Alert)} {w : Run (S × Alert)}
    (h : Transit M s t c k) (g : Decision M L u i j t r d)
    (same : w.1 = r.1) (le : w.2 + k + d ≤ c + r.2 + e) :
    Decision M L u i j s w e := by
  unfold Decision Charge
  rw [same]
  exact ⟨h.chain g.1 le,g.2⟩

/-- Apply a scalar test to the answers retained by a probe. -/
def finish (f : T → Run Alert) (p : S × T) : Run (S × Alert) :=
  Cost.bind (f p.2) fun z => ret (p.1,z)

theorem finish_checked {f : T → Run Alert} (h : Expr Bit f) :
    Checked Bit (finish (S := S) f) := by
  have e : Expr Bit (fun z : S × T => f z.2) := .input (.snd .arg) h
  exact .bind e (.value (.split .fst .arg))

end GMP.Panels.Short
