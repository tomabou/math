import Rank2.OnlineLocal.Serial
import Rank2.OnlineLocal.Must
import Rank2.OnlineLocal.Guard

/-! Search a dynamic set without first materializing it. One lazy
branch per radix level adds a constant to the coefficient.  At least
one key is visited in every nonempty subtree, including when its left
child was empty. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Bag
open Online Large Sparse
variable {W : Wire} {I : Type} [Address I] {p : I → Code W Flag}
    {c a h b : ℕ} {l r : Node I}

omit [Address I] in
theorem append_seek (p : I → Code W Flag) (l r : List I) :
    Flow.seek p (l++r) = (Flow.seek p l).bind (fun
      | some i => .ret (some i)
      | none => Flow.seek p r) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.cons_append,Flow.seek,ih]
    rfl

omit [Address I] in
theorem seek_floor (p : I → Code W Flag) (l : List I) (hl : 0 < l.length) :
    Must (Flow.seek p l) 1 := by
  cases l with
  | nil => simp at hl
  | cons i l => rw [Flow.seek];exact Must.start _ _

def charge (c h : ℕ) := c+4*(h+1)

@[macro_inline] def step (L : EF (Flow.seek p l.elems) (charge c h) 1)
    (R : Unit → EF (Flow.seek p r.elems) (charge c h) 1)
    (ht : Node.Shape (h+1) b (Node.fork l r)) :
    EF (Flow.seek p (Node.fork l r).elems) (charge c (h+1)) 1 := by
  have hf : Must (Flow.seek p (l.elems++r.elems)) 1 :=
    seek_floor _ _ (ht.inhabited (by simp))
  rw [append_seek] at hf
  refine EF'.relabel (p:=Flow.bind (Flow.seek p l.elems) (fun
      | some i => .ret (some i)
      | none => Flow.seek p r.elems)) ?_ (by rw [Node.elems,append_seek])
  refine (EF'.bind L (out:=id) (b:=1) (fun x => ?_)).transfer hf.pays
    (by unfold charge;omega) (by unfold charge;omega)
  cases x with
  | none => exact R ()
  | some i => exact EF.ret (some i)

/-- The traversal needs no knowledge of the underlying interval or
its height. In particular it never builds a list of thresholds. -/
def probeTree (g : Guard (I → Code W Flag)) (f : ∀ i, EC (g.spec i) c a)
    {K : Type} [Field K] [DecidableEq K] (v : K → ℕ) :
    Node I → Storage W K → Run (Option I × Storage W K)
  | .nil, x => .step (none,x) 8
  | .leaf i, x => branch ((f i).run v x)
      (fun _ => .step (some i,x) 8) (fun _ => .step (none,x) 8)
  | .fork l r, x => chain (probeTree g f v l x) fun y =>
      match y.1 with
      | none => probeTree g f v r y.2
      | some i => .step (some i,y.2) 8

theorem probeTree_ok (g : Guard (I → Code W Flag)) (f : ∀ i, EC (g.spec i) c a)
    (hc : a+2 ≤ c) {t : Node I} (ht : Node.Shape h b t) :
    ∃ z : EF (Flow.seek g.spec t.elems) (charge c h) 1,
      ∀ {K : Type} [Field K] [DecidableEq K] (v : K → ℕ) x,
        probeTree g f v t x = z.run v x := by
  induction ht with
  | nil =>
    refine ⟨EF.ret none,?_⟩
    intro K _ _ v x
    rw [probeTree]
    rfl
  | @leaf i _ _ =>
    refine ⟨(EF'.test (view:=id) ((f i).mono (d:=charge c 0) (by unfold charge;omega) le_rfl)
      (fun _ => EF.ret (some i)) (fun _ => EF.ret none) (by unfold charge;omega)).pad,?_⟩
    intro K _ _ v x
    rw [probeTree]
    rfl
  | fork hl hr hn ih jh =>
    obtain ⟨L,lh⟩ := ih
    obtain ⟨R,rh⟩ := jh
    refine ⟨step L (fun _ => R) (.fork hl hr hn),?_⟩
    intro K _ _ v x
    rw [probeTree,lh]
    simp only [step,EF'.relabel,EF'.bind,EF'.transfer]
    congr 1
    funext y
    rcases y with ⟨_|i,y⟩
    · exact rh _ _
    · rfl

def walk (g : Guard (I → Code W Flag)) (f : ∀ i, EC (g.spec i) c a) (hc : a+2 ≤ c)
    (t : Node I) (h b : ℕ) (ht : Node.Shape h b t) :
    EF (Flow.seek g.spec t.elems) (charge c h) 1 where
  run v x := probeTree g f v t x
  ok := by
    obtain ⟨z,hz⟩ := probeTree_ok g f hc ht
    intro K _ _ N v x y hx
    rw [hz]
    exact z.ok v hx
  same := by
    obtain ⟨z,hz⟩ := probeTree_ok g f hc ht
    intro K _ _ v w x
    rw [hz,hz]
    exact z.same v w x

@[macro_inline] def search [DecidableEq I] (s : Bag I)
    (f : ∀ i, EC (p i) c a) (hc : a+2 ≤ c) :
    EF (Flow.seek p (ordered s.view)) (c+price (Address.span I)) 1 := by
  let z := Guard.call (P:=fun p => (∀ i, EC (p i) c a) →
      EF (Flow.seek p s.root.elems) (charge c (Sparse.levels (Address.span I))) 1)
    (fun g f => walk g f hc _ _ _ s.fit) p f
  exact (z.mono (d:=c+price (Address.span I)) (by unfold charge price;omega) le_rfl).relabel
    (by rw [←s.list_val];simp [list,Node.scan_val])

end Rank2.OnlineLocal.Bag
