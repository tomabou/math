import GMP.Panels.Decoder.Part
import GMP.Panels.Decoder.Two

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

namespace Schedule

variable (E : Schedule p (Q ∩ h.pairs i))


open GMP.Trail

noncomputable def projected (L : Library) (e : Event (2*p)) :=
  if E.restrict (h.beta i Q) e.1 = 0 then 0
  else Trail.endpoint L (num (E.node n e.1)) (h.CutId i) (h.target i Q+e.2.toNat)

noncomputable def keysOf (L : Library) : Fin (2*(2*p)) → ℕ := E.projected L ∘ labels (2*p)

theorem endpoint_bound (ok : Valid h L) (hi : h.family.keep k i)
    (live : (config G.matrix s).real x = true) (f : ℕ) :
    Trail.endpoint L (num x) (h.CutId i) f < Tree.capacity n m := by
  obtain ⟨l,walk⟩ := ok.real live
  obtain ⟨a,b,rfl,yes,no,_⟩ := walk.prefix_sum (ok.prefix_closed hi f)
  rw [ok.step_prefix hi f walk yes no]
  cases b with
  | nil => simp [front,ids,Tree.capacity]
  | cons z _ => exact Names.bound z.1

theorem capacity (ok : Valid h L) (hi : h.family.keep k i) (j : Fin (2*(2*p))) :
    E.keysOf L j < Tree.capacity n m := by
  rw [keysOf,Function.comp_apply,projected]
  split
  · unfold Tree.capacity; omega
  exact endpoint_bound (x:=E.node n (labels (2*p) j).1) ok hi rfl _

theorem edge_value (ok : Valid h L) (hi : h.family.keep k i) (v : Node n m) (j : Fin (2*p)) :
    ∑ b : Bool, one (E.projected L (j,b)) (num v) =
      h.beta i Q (E.node n j) * h.sectionMark i (h.target i Q) (E.node n j) v := by
  have row : (config G.matrix s).real (E.node n j) = true := rfl
  rw [Fintype.sum_bool,add_comm]
  change unitOf (E.projected L (j,false)) v + unitOf (E.projected L (j,true)) v = _
  by_cases zero : h.beta i Q (E.node n j) = 0
  · simp [projected,restrict,zero]
  rw [nowhere _ zero,one_mul]
  simp only [projected,restrict,zero,ite_false,Bool.toNat_false,Bool.toNat_true,
    Nat.add_zero]
  exact ok.layer row hi _ _

theorem keys_value (ok : Valid h L) (hi : h.family.keep k i) (v : Node n m) :
    Odd.parity (E.keysOf L) (num v) = h.lifted i Q v := by
  have eq := (labels (2*p)).sum_comp (fun e => one (E.projected L e) (num v))
  refine eq.trans ?_
  rw [Fintype.sum_prod_type,h.decode ok.lineage hi]
  simp only [E.edge_value ok hi v]
  exact E.sum h (fun x => h.beta i Q x * h.sectionMark i (h.target i Q) x v)

end Schedule

end GMP.Panels.Decoder
