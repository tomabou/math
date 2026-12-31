import Rank2.OnlineLocal.PeelWalk
import Rank2.OnlineLocal.Guard

/-! A logarithmic number of interval checks, with the number of
rounds obtained by doubling. Only the selected interval is split. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.PeelRun
open Online Local.Chase Local.Chase.Paid Large Peel
variable {m c a : ℕ} {W : Wire} {val : Line m → Code W Scalar}

theorem has_equal (val : Line m → Code W Scalar) (e : Line m) (k n : ℕ) :
    Must (equal val e k n) 1 :=
  ((has_label e (vertex k)).bind _).weaken (by unfold depth;omega)

@[macro_inline] def interval (v : ∀ i, EC (val i) c a) (hc : 384+a ≤ c)
    (e : Line m) (k n : ℕ) : EF (equal val e k n) c 2 := by
  let mark (k : ℕ) : EF (label e (vertex (W:=W) k)) c 0 :=
    (lineLabel e (vertexAt W m k)).mono (by omega) le_rfl
  unfold equal
  refine EF'.bind (mark k) (out:=id) (b:=1)
    (f:=fun i => (label e (vertex (k+n))).bind (fun j =>
      Flow.test (span val k n i j) (Flow.ret true) (Flow.ret false))) fun i => ?_
  refine EF'.bind (mark (k+n)) (out:=id) (b:=0) (f:=fun j =>
    Flow.test (span val k n i j) (Flow.ret true) (Flow.ret false)) fun j => ?_
  let p := (factor W m k n).mono (d:=c) (by omega) le_rfl
  let z : EC (span val k n i j) c 0 := EC.isZero (EC.sub (EC.seq .fst (v i))
    (EC.mul p (EC.seq .fst (v j)) (by omega)) (by omega)) (by omega)
  exact EF'.test z (fun _ => EF.ret true) (fun _ => EF.ret false) (by omega)

@[macro_inline] def divideLoop (v : ∀ i, EC (val i) c a) (hc : 384+a ≤ c)
    (e : Line m) (l : List ℕ) :
    ∀ k n, EF (bisect val e l.length k n) (c+8) 0 := by
  let atRow (k : ℕ) : EF (label e (row (W:=W) k)) (c+8) 0 :=
    (lineLabel e (rowAt W m k)).mono (by omega) le_rfl
  refine traverse (P:=fun l : List ℕ => ∀ k n, EF (bisect val e l.length k n) (c+8) 0)
    (fun _ k _ => atRow k) (fun _ l ih k n => ?_) l
  rw [List.length_cons,Paid.bisect]
  split
  · exact atRow k
  · refine EF'.next (interval v hc e k (n/2)) (out:=id)
      (fun ok => ?_) (has_equal _ _ _ _).pays (by omega)
    split
    · exact ih () (k+n/2) (n-n/2)
    · exact ih () k (n/2)

abbrev Splitter (c a : ℕ) (v : Line m → Code W Scalar) :=
  (∀ i, EC (v i) c a) → 384+a ≤ c → ∀ e (l : List ℕ) k n,
    EF (bisect v e l.length k n) (c+8) 0

def cutAt {m : ℕ} (W : Wire) (c a : ℕ) (g : Guard (Line m → Code W Scalar)) :
    Splitter c a g.spec := fun v hc e l k n => divideLoop v hc e l k n

@[macro_inline] def divide (v : ∀ i, EC (val i) c a) (hc : 384+a ≤ c)
    (e : Line m) (l : List ℕ) (k n : ℕ) :
    EF (bisect val e l.length k n) (c+8) 0 :=
  Guard.call (P:=Splitter c a) (cutAt W c a) val v hc e l k n

@[macro_inline] def find (v : ∀ i, EC (val i) c a) (hc : 384+a ≤ c)
    (e : Line m) (l : List ℕ) (hl : l.length = depth m) (p : ℕ) :
    EF (search val e p) (c+8) 0 := by
  unfold search
  refine EF'.next (interval v hc e 0 p) (out:=id) (fun ok => ?_)
    (has_equal _ _ _ _).pays (by omega)
  let u := if ok then p else 0
  let r := if ok then 2*m-p else p
  exact (divide v hc e l u r).relabel (by
    dsimp [u,r]
    cases ok <;> simp [hl])

def pivot (W : Wire) (m : ℕ) : EC (cut (W:=W) (m:=m)) 256 16 := by emit_ec

@[macro_inline] def chase (v : ∀ i, EC (val i) c a) (hc : 384+a ≤ c)
    (e : Line m) : EF (walk val e) (c+8) 0 := by
  let t := Sparse.thresholds (2*m-1)
  have ht : Charge t (18*(width (2*m)+1)) :=
    ⟨(Sparse.thresholds_ok _).2.1,(Sparse.thresholds_ok _).2.2⟩
  have he : t.val.length = depth m := by
    change _ = Nat.log 2 (2*m)+1
    rw [←width_eq]
    simp only [t,(Sparse.thresholds_ok _).1,cuts_length,width]
  let p := EF'.charge t ht (dispatch (pivot W m) (by decide) (2*m))
  let q := p.transfer (d:=383) (b:=0) (Must.lookup _ _ _).pays (by decide)
    (by rw [width_eq];omega)
  exact EF'.next (out:=id) q (fun i => find v hc e t.val he i)
    ((Must.lookup _ (depth m) _).weaken (by unfold depth;omega)).pays (by omega)

end Rank2.OnlineLocal.PeelRun
