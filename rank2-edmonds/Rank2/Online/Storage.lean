import Rank2.Online.Tree

/-! The online machine uses immutable balanced dictionaries for tables.
The single parameter N bounds the size of the largest allocation so far. -/
set_option autoImplicit false
namespace Rank2.Online

@[reducible] def Storage (A : Wire) (K : Type) : Type := match A with
  | .field => K
  | .fixed I => I
  | .prod B C => Storage B K × Storage C K
  | .table I B => Store I (Storage B K)

def limit (N : ℕ) : ℕ := Nat.log 2 N + 2

theorem limit_mono {N M : ℕ} (h : N ≤ M) : limit N ≤ limit M :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

variable {K : Type}
def Rep (N : ℕ) : (A : Wire) → Storage A K → A K → Prop
  | .field, x, y => x=y
  | .fixed _, x, y => x=y
  | .prod B C, x, y => Rep N B x.1 y.1 ∧ Rep N C x.2 y.2
  | .table _ B, x, y =>
      x.tree.depth ≤ limit N ∧ ∀ i, Rep N B (x.read i).val (y i)

namespace Rep
variable {A B : Wire} {N M : ℕ} {I : Type}
  {x : Storage A K} {y z : A K}

theorem mono (h : Rep N A x y) (hm : N ≤ M) : Rep M A x y := by
  induction A with
  | field | fixed => exact h
  | prod _ _ hl hr => exact ⟨hl h.1,hr h.2⟩
  | table _ _ ih => exact ⟨h.1.trans (limit_mono hm),fun i => ih (h.2 i)⟩

theorem uniq (h : Rep N A x y) (g : Rep M A x z) : y=z := by
  induction A with
  | field | fixed => simp only [Rep] at h g; exact h.symm.trans g
  | prod _ _ hl hr => exact Prod.ext (hl h.1 g.1) (hr h.2 g.2)
  | table _ _ ih => exact funext fun i => ih (h.2 i) (g.2 i)

theorem scalar {u v : K} (h : Rep N Scalar u v) : u=v := h

theorem addr {u v : I} (h : Rep (K:=K) N (Addr I) u v) : u=v := h

theorem pair {u : Storage B K} {v : B K} (h : Rep N A x y) (g : Rep N B u v) :
    Rep N (Both A B) (x,u) (y,v) := ⟨h,g⟩

theorem write [DecidableEq I] {t : Store I (Storage A K)} {s : I → A K}
    (h : Rep N (Table I A) t s) (i : I) (g : Rep N A x y) :
    Rep N (Table I A) (t.put i x).val (Function.update s i y) := by
  refine ⟨(t.put_cost i x).2.2.le.trans h.1,fun j => ?_⟩
  rw [Store.read_put]
  by_cases e : i=j
  · subst j
    simpa using g
  · simpa [e,Function.update_of_ne (Ne.symm e)] using h.2 j

end Rep
end Rank2.Online
