import GMP.Panels.Decoder.Keys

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

open GMP.Cost GMP.Structures.Generation


abbrev Requests := (ℕ × ℕ) × (Trail.Library × Array ℕ) × Array Bit

def request (q : Requests × ℕ) : Run (Requests × ℕ) :=
  Cost.bind (Cost.div q.2 2) fun j =>
  Cost.bind (Cost.mod q.2 2) fun b =>
  Cost.bind (Cost.read q.1.2.2 j 0) fun v =>
  branch (isZero v)
    (fun _ => ret (q.1,0))
    (fun _ =>
      Cost.bind (rawAt (q.1.2.1.2,j)) fun e =>
      Cost.bind (frame Trail.project ((q.1.1,q.1.2.1.2,q.1.2.2,b),q.1.2.1.1,e,q.1.1)) fun z =>
      let r : Requests := (z.1.1,(z.2.1,z.1.2.1),z.1.2.2.1)
      branch (Cost.eq z.1.2.2.2 0)
        (fun _ => ret (r,z.2.2.1)) (fun _ => ret (r,z.2.2.2)))

theorem request_checked : Checked Bit (fill request 0) := by
  exact fill_checked .index (by certify_cost [rawAt_expr,Trail.project_checked]) _

def ProjectBound (c : ℕ) := ∀ L i j f, (Trail.project (L,i,j,f)).2 ≤ c*(1+L.2.1)

namespace Schedule

variable {E : Schedule p (Q ∩ h.pairs i)} {c : ℕ}
    (sel : Encodes X (Fin.val ∘ E.id)) (β : Small.Bits (E.restrict (h.beta i Q)) Y)
    (price : ProjectBound c)

include sel β price

theorem request_spec (L : Trail.Library) (j : Fin (2*p)) (b : Bool) :
    let d : Requests := ((h.CutId i,h.target i Q),(L,X),Y)
    let z := request (d,address (j,b))
    z.1 = (d,E.projected L (j,b)) ∧ z.2 ≤ 23+c*(1+L.2.1) := by
  simp only [request,Cost.bind,Cost.div,Cost.mod,address_div,address_mod,
    Cost.read,β.2 j,Option.getD_some,branch,isZero,ret,decide_eq_true_eq,projected]
  by_cases zero : E.restrict (h.beta i Q) j = 0
  · simp [zero]
    omega
  have lim := price L (num (E.node n j)) (h.CutId i) (h.target i Q)
  have eq := Trail.project_eq L (num (E.node n j)) (h.CutId i) (h.target i Q)
  rw [eq] at lim
  cases b <;>
    simp only [zero,ite_false,raw sel n j,frame,eq,Cost.eq,Bool.toNat_true,Bool.toNat_false,
      decide_true,decide_false,Bool.false_eq_true,ite_true,Nat.add_zero,Nat.one_ne_zero] <;>
    exact ⟨trivial,by omega⟩

theorem requests_spec (L : Trail.Library) :
    let d : Requests := ((h.CutId i,h.target i Q),(L,X),Y)
    let z := fill request 0 (2*(2*p),d)
    z.1.1 = d ∧ Encodes z.1.2 (E.keysOf L) ∧
      z.2 ≤ 3+2*(2*p)*(23+c*(1+L.2.1)+7) := by
  apply indexed (k:=23+c*(1+L.2.1))
  intro j
  obtain ⟨⟨d,b⟩,rfl⟩ := (number_bijective (p:=2*p)).2 j
  rw [keysOf,Function.comp_apply,labels_number]
  exact request_spec sel β price L d b

end Schedule

end GMP.Panels.Decoder
