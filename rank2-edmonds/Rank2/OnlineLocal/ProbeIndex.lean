import Rank2.OnlineLocal.ProjectIndex
import Rank2.OnlineLocal.Loops

/-! Lazy subtree traversal. Each failed comparison opens its left
child only, and opens its right child only if the left failed.
A path is represented by the already computed dyadic endpoints. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online Keys.Tree Keys.Tree.Permit Large
variable {m n h w a b c d : ℕ} {A : Wire} {i j : Fin n} {q : Line m → Code A Flag}

abbrev Walker (i j : Fin n) (q : Line m → Code A Flag) (c d h : ℕ) :=
  ∀ b w, w=2^h → ∀ a, 2*a+16*h+d+256 ≤ c →
    ∀ p : Guard (Code A ((part m h b).Input n)), EC p.spec c a →
      EF (probe i j q (part m h b) p.spec) c 2

@[macro_inline] def call (f : Walker i j q c d h) (hs : w=2^h)
    (hc : 2*a+16*h+d+256 ≤ c) {p : Code A ((part m h b).Input n)} (e : EC p c a) :
    EF (probe i j q (part m h b) p) c 2 :=
  Guard.call (P:=fun p => EC p c a → EF (probe i j q (part m h b) p) c 2)
    (f b w hs a hc) p e

@[macro_inline] def descendAt (i j : Fin n) (f : ∀ e, EC (q e) c d) :
    ∀ h, Walker i j q c d h := by
  refine OnlineLocal.descend (P:=Walker i j q c d) (fun _ => ?_) fun h go => ?_
  · intro b w hs a hc
    by_cases hp : b < 2*m
    · rw [occupied hp]
      intro p ep
      rw [probe]
      refine (EF'.test (atNode i j ep (by omega)) (fun _ => EF.ret none)
        (fun _ => EF'.test (f _) (fun _ => EF.ret none)
          (fun _ => EF.ret (some _)) (by omega)) (by omega)).pad
    · rw [padding hp]
      intro p ep
      rw [probe]
      exact (EF.ret none).pad
  · intro b w hs a hc
    rw [full hs]
    intro p ep
    rw [probe]
    refine (EF'.test (d:=5) (atNode i j ep (by omega)) (fun _ => EF.ret none)
      (fun _ => ?_) (by omega)).pad
    refine EF'.bind (out:=id) (b:=2)
      (call (go ()) (b:=b) (a:=a+8) (half hs) (by omega)
        (west (l:=part m h b) (r:=part m h (b+w/2)) ep)) fun x => ?_
    cases x with
    | some k => exact (EF.ret (some k)).pad
    | none =>
      exact call (go ()) (b:=b+w/2) (a:=a+8) (half hs) (by omega)
        (east (l:=part m h b) (r:=part m h (b+w/2)) ep)

def hidden (i j : Fin n) (u : Guard Wire) (g : Guard (Line m → Code u.spec Flag))
    (f : ∀ e, EC (g.spec e) c d) (h b w a : ℕ) (hs : w=2^h)
    (hc : 2*a+16*h+d+256 ≤ c) (p : Guard (Code u.spec ((part m h b).Input n))) (e : EC p.spec c a) :
    EF (probe i j g.spec (part m h b) p.spec) c 2 :=
  descendAt i j f h b w hs a hc p e

@[macro_inline] def engine (i j : Fin n) (g : Guard (Line m → Code A Flag))
    (f : ∀ e, EC (g.spec e) c d) (h b w a : ℕ) (hs : w=2^h)
    (hc : 2*a+16*h+d+256 ≤ c) (p : Guard (Code A ((part m h b).Input n))) (e : EC p.spec c a) :
    EF (probe i j g.spec (part m h b) p.spec) c 2 :=
  Guard.call (P:=fun A => ∀ g : Guard (Line m → Code A Flag), (∀ e, EC (g.spec e) c d) →
    ∀ p : Guard (Code A ((part m h b).Input n)), EC p.spec c a →
      EF (probe i j g.spec (part m h b) p.spec) c 2)
    (fun u g f p e => hidden i j u g f h b w a hs hc p e) A g f p e

@[macro_inline] def guarded (i j : Fin n) (f : ∀ e, EC (q e) c d)
    (hs : w=2^h) (hc : 2*a+16*h+d+256 ≤ c)
    {p : Code A ((part m h b).Input n)} (e : EC p c a) :
    EF (probe i j q (part m h b) p) c 2 :=
  Guard.call (P:=fun q => (∀ e, EC (q e) c d) →
      EF (probe i j q (part m h b) p) c 2)
    (fun g f => Guard.call (P:=fun p => EC p c a → EF (probe i j g.spec (part m h b) p) c 2)
      (engine i j g f h b w a hs hc) p e) q f

end Rank2.OnlineLocal.Block
